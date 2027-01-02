use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::ast::{
    AsFunction, Classification, Env, Expr, InstanceDefinitions, LivenessProperty, PropertyPart,
    SafetyProperty, Spec, Value, WrittenConjunct,
};
use crate::checker::{CheckerConfig, LivenessEngine, Postcondition};

/// The warning for a run that asks for the bounded `Nat` and `Int` of earlier versions.
pub const BOUNDED_INTEGERS_WARNING: &str = "symbolic integers cannot be turned off: Nat and Int \
     are infinite sets, as in TLC, and enumerating them is an error; replace them with a finite \
     set, such as the cfg CONSTANT Nat <- Small, to enumerate one";

#[derive(Debug)]
pub struct TlcConfig {
    pub init: Option<Arc<str>>,
    pub next: Option<Arc<str>>,
    pub specification: Option<Arc<str>>,
    pub constants: Vec<(Arc<str>, Value)>,
    pub substitutions: Vec<(Arc<str>, Arc<str>)>,
    pub module_substitutions: Vec<ModuleScoped<Arc<str>>>,
    pub module_constants: Vec<ModuleScoped<Value>>,
    pub invariants: Vec<Arc<str>>,
    pub properties: Vec<Arc<str>>,
    pub symmetry: Option<Arc<str>>,
    pub view: Option<Arc<str>>,
    pub unsupported: Vec<(String, Arc<str>)>,
    pub check_deadlock: Option<bool>,
    /// `SYMBOLIC_INTEGERS`, which has no effect: `Nat` and `Int` are always infinite.
    pub symbolic_integers: Option<bool>,
    pub constraints: Vec<Arc<str>>,
    pub action_constraints: Vec<Arc<str>>,
    pub postconditions: Vec<Arc<str>>,
}

impl TlcConfig {
    fn new() -> Self {
        Self {
            init: None,
            next: None,
            specification: None,
            constants: Vec::new(),
            substitutions: Vec::new(),
            module_substitutions: Vec::new(),
            module_constants: Vec::new(),
            invariants: Vec::new(),
            properties: Vec::new(),
            symmetry: None,
            view: None,
            unsupported: Vec::new(),
            check_deadlock: None,
            symbolic_integers: None,
            constraints: Vec::new(),
            action_constraints: Vec::new(),
            postconditions: Vec::new(),
        }
    }
}

/// A cfg `Name <- [Module] Def` or `Name = [Module] value`: the definition of
/// `Name` that `Module` sees is replaced, wherever it is used.
#[derive(Debug, Clone, PartialEq)]
pub struct ModuleScoped<T> {
    pub name: Arc<str>,
    pub module: Arc<str>,
    pub replacement: T,
}

#[derive(Debug, Clone, PartialEq)]
enum Token {
    Keyword(String),
    Ident(String),
    Int(i64),
    Str(String),
    Eq,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    LTuple,
    RTuple,
    MapsTo,
    Substitute,
    ColonGt,
    AtAt,
    Arrow,
    Comma,
}

fn tokenize(input: &str) -> Result<Vec<Token>, String> {
    let mut tokens = Vec::new();
    let chars: Vec<char> = input.chars().collect();
    let mut i = 0;

    while i < chars.len() {
        if chars[i].is_ascii_whitespace() {
            i += 1;
            continue;
        }

        if chars[i] == '\\' && i + 1 < chars.len() && chars[i + 1] == '*' {
            i += 2;
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            continue;
        }

        if chars[i] == '(' && i + 1 < chars.len() && chars[i + 1] == '*' {
            i += 2;
            loop {
                if i + 1 >= chars.len() {
                    return Err("unterminated block comment".to_string());
                }
                if chars[i] == '*' && chars[i + 1] == ')' {
                    i += 2;
                    break;
                }
                i += 1;
            }
            continue;
        }

        if chars[i] == '=' {
            tokens.push(Token::Eq);
            i += 1;
            continue;
        }

        if chars[i] == '{' {
            tokens.push(Token::LBrace);
            i += 1;
            continue;
        }

        if chars[i] == '}' {
            tokens.push(Token::RBrace);
            i += 1;
            continue;
        }

        if chars[i] == ',' {
            tokens.push(Token::Comma);
            i += 1;
            continue;
        }

        if chars[i] == '[' {
            tokens.push(Token::LBracket);
            i += 1;
            continue;
        }

        if chars[i] == ']' {
            tokens.push(Token::RBracket);
            i += 1;
            continue;
        }

        if chars[i] == '<' && i + 1 < chars.len() && chars[i + 1] == '<' {
            tokens.push(Token::LTuple);
            i += 2;
            continue;
        }

        if chars[i] == '<' && i + 1 < chars.len() && chars[i + 1] == '-' {
            tokens.push(Token::Substitute);
            i += 2;
            continue;
        }

        if chars[i] == '>' && i + 1 < chars.len() && chars[i + 1] == '>' {
            tokens.push(Token::RTuple);
            i += 2;
            continue;
        }

        if chars[i] == '|' && i + 2 < chars.len() && chars[i + 1] == '-' && chars[i + 2] == '>' {
            tokens.push(Token::MapsTo);
            i += 3;
            continue;
        }

        if chars[i] == ':' && i + 1 < chars.len() && chars[i + 1] == '>' {
            tokens.push(Token::ColonGt);
            i += 2;
            continue;
        }

        if chars[i] == '@' && i + 1 < chars.len() && chars[i + 1] == '@' {
            tokens.push(Token::AtAt);
            i += 2;
            continue;
        }

        if chars[i] == '-' && i + 1 < chars.len() && chars[i + 1] == '>' {
            tokens.push(Token::Arrow);
            i += 2;
            continue;
        }

        if chars[i] == '"' {
            i += 1;
            let mut s = String::new();
            while i < chars.len() && chars[i] != '"' {
                if chars[i] == '\\' && i + 1 < chars.len() {
                    s.push(chars[i]);
                    s.push(chars[i + 1]);
                    i += 2;
                    continue;
                }
                s.push(chars[i]);
                i += 1;
            }
            if i >= chars.len() {
                return Err("unterminated string literal".to_string());
            }
            i += 1;
            tokens.push(Token::Str(s));
            continue;
        }

        if chars[i] == '-' && i + 1 < chars.len() && chars[i + 1].is_ascii_digit() {
            i += 1;
            let mut num = String::new();
            while i < chars.len() && chars[i].is_ascii_digit() {
                num.push(chars[i]);
                i += 1;
            }
            if chars.get(i).is_some_and(|next| is_word_character(*next)) {
                return Err(format!("expected a number, got -{num}{}", chars[i]));
            }
            let n: i64 = num
                .parse()
                .map_err(|_| format!("invalid integer: -{}", num))?;
            tokens.push(Token::Int(-n));
            continue;
        }

        if chars[i].is_ascii_digit() {
            let mut word = String::new();
            while i < chars.len() && is_word_character(chars[i]) {
                word.push(chars[i]);
                i += 1;
            }
            if word.contains(|character: char| !character.is_ascii_digit()) {
                tokens.push(Token::Ident(name_with_a_letter(word)?));
                continue;
            }
            let n: i64 = word
                .parse()
                .map_err(|_| format!("invalid integer: {word}"))?;
            tokens.push(Token::Int(n));
            continue;
        }

        if chars[i].is_ascii_alphabetic() || chars[i] == '_' {
            let mut word = String::new();
            while i < chars.len() && is_word_character(chars[i]) {
                word.push(chars[i]);
                i += 1;
            }
            let is_keyword = matches!(
                word.as_str(),
                "INIT"
                    | "NEXT"
                    | "SPECIFICATION"
                    | "CONSTANT"
                    | "CONSTANTS"
                    | "INVARIANT"
                    | "INVARIANTS"
                    | "PROPERTY"
                    | "PROPERTIES"
                    | "SYMMETRY"
                    | "CHECK_DEADLOCK"
                    | "SYMBOLIC_INTEGERS"
                    | "CONSTRAINT"
                    | "CONSTRAINTS"
                    | "ACTION_CONSTRAINT"
                    | "ACTION_CONSTRAINTS"
                    | "VIEW"
                    | "ALIAS"
                    | "_PERIODIC"
                    | "_RL_REWARD"
                    | "_POSSIBLE"
                    | "POSTCONDITION"
                    | "POSTCONDITIONS"
            );
            if is_keyword {
                tokens.push(Token::Keyword(word));
            } else {
                tokens.push(Token::Ident(name_with_a_letter(word)?));
            }
            continue;
        }

        return Err(format!("unexpected character: '{}'", chars[i]));
    }

    Ok(tokens)
}

/// `word` as a name, which has a letter: without this, `10_000` would be a model value.
fn name_with_a_letter(word: String) -> Result<String, String> {
    match word.contains(|character: char| character.is_ascii_alphabetic()) {
        true => Ok(word),
        false => Err(format!("expected a name or a number, got '{word}'")),
    }
}

fn is_word_character(character: char) -> bool {
    character.is_ascii_alphanumeric() || character == '_'
}

fn is_keyword(tok: &Token) -> bool {
    matches!(tok, Token::Keyword(_))
}

fn collect_model_values(val: &Value, out: &mut Vec<Arc<str>>) {
    match val {
        Value::Model(name) => out.push(name.clone()),
        Value::Set(s) => s.iter().for_each(|v| collect_model_values(v, out)),
        Value::Tuple(t) => t.iter().for_each(|v| collect_model_values(v, out)),
        Value::Record(r) => r.values().for_each(|v| collect_model_values(v, out)),
        Value::Fn(f) => f.iter().for_each(|(k, v)| {
            collect_model_values(k, out);
            collect_model_values(v, out);
        }),
        _ => {}
    }
}

pub fn bind_model_value_names(domains: &mut Env, spec: &Spec, defs: &crate::ast::DefinitionMap) {
    let mut names = Vec::new();
    for (_, val) in domains.iter() {
        collect_model_values(val, &mut names);
    }
    for name in names {
        let shadows_something = domains.contains_key(&name)
            || defs.contains_key(&name)
            || spec.definitions.contains_key(&name)
            || spec.vars.contains(&name)
            || spec.constants.contains(&name);
        if !shadows_something {
            domains.insert(name.clone(), Value::Model(name));
        }
    }
}

fn parse_constant_value_from_tokens(tokens: &[Token], pos: &mut usize) -> Result<Value, String> {
    let first = parse_constant_maps_to(tokens, pos)?;
    if !matches!(tokens.get(*pos), Some(Token::AtAt)) {
        return Ok(first);
    }
    let points = |operand: &Value| match operand.as_function() {
        AsFunction::Listed(points) => Ok(points.into_owned()),
        AsFunction::Unlisted(_) | AsFunction::NotAFunction => Err(format!(
            "'@@' requires function operands built with ':>', got {}",
            crate::checker::format_value(operand)
        )),
    };
    let mut merged = points(&first)?;
    while matches!(tokens.get(*pos), Some(Token::AtAt)) {
        *pos += 1;
        let operand = parse_constant_maps_to(tokens, pos)?;
        for (k, v) in points(&operand)? {
            merged.entry(k).or_insert(v);
        }
    }
    Ok(Value::func(merged))
}

fn parse_constant_maps_to(tokens: &[Token], pos: &mut usize) -> Result<Value, String> {
    let key = parse_constant_primary(tokens, pos)?;
    if !matches!(tokens.get(*pos), Some(Token::ColonGt)) {
        return Ok(key);
    }
    *pos += 1;
    let value = parse_constant_primary(tokens, pos)?;
    let mut m = BTreeMap::new();
    m.insert(key, value);
    Ok(Value::func(m))
}

fn parse_constant_primary(tokens: &[Token], pos: &mut usize) -> Result<Value, String> {
    if *pos >= tokens.len() {
        return Err("expected value, got end of input".to_string());
    }

    match &tokens[*pos] {
        Token::Int(n) => {
            let val = Value::Int(*n);
            *pos += 1;
            Ok(val)
        }
        Token::Str(s) => {
            let val = Value::Str(Arc::from(s.as_str()));
            *pos += 1;
            Ok(val)
        }
        Token::Ident(s) if s == "TRUE" => {
            *pos += 1;
            Ok(Value::Bool(true))
        }
        Token::Ident(s) if s == "FALSE" => {
            *pos += 1;
            Ok(Value::Bool(false))
        }
        Token::LBrace => {
            *pos += 1;
            let mut set = BTreeSet::new();
            if *pos < tokens.len() && tokens[*pos] == Token::RBrace {
                *pos += 1;
                return Ok(Value::set(set));
            }
            loop {
                let val = parse_constant_value_from_tokens(tokens, pos)?;
                set.insert(val);
                if *pos >= tokens.len() {
                    return Err("expected '}' or ','".to_string());
                }
                if tokens[*pos] == Token::RBrace {
                    *pos += 1;
                    break;
                }
                if tokens[*pos] == Token::Comma {
                    *pos += 1;
                } else {
                    return Err(format!("expected ',' or '}}', got {:?}", tokens[*pos]));
                }
            }
            Ok(Value::set(set))
        }
        Token::LTuple => {
            *pos += 1;
            let mut items = Vec::new();
            if matches!(tokens.get(*pos), Some(Token::RTuple)) {
                *pos += 1;
                return Ok(Value::tuple(items));
            }
            loop {
                items.push(parse_constant_value_from_tokens(tokens, pos)?);
                match tokens.get(*pos) {
                    Some(Token::RTuple) => {
                        *pos += 1;
                        break;
                    }
                    Some(Token::Comma) => *pos += 1,
                    other => return Err(format!("expected ',' or '>>', got {:?}", other)),
                }
            }
            Ok(Value::tuple(items))
        }
        Token::LBracket => {
            *pos += 1;
            let mut fields = BTreeMap::new();
            loop {
                let field = match tokens.get(*pos) {
                    Some(Token::Ident(name)) => {
                        let name = name.clone();
                        *pos += 1;
                        name
                    }
                    other => {
                        return Err(format!("expected record field name, got {:?}", other));
                    }
                };
                match tokens.get(*pos) {
                    Some(Token::MapsTo) => *pos += 1,
                    Some(Token::Arrow) | Some(Token::ColonGt) => {
                        return Err(
                            "function-set syntax '[S -> T]' / '[f: S]' is not a concrete value; \
                             provide an explicit record '[field |-> value]' instead"
                                .to_string(),
                        );
                    }
                    other => {
                        return Err(format!(
                            "expected '|->' after record field, got {:?}",
                            other
                        ));
                    }
                }
                let value = parse_constant_value_from_tokens(tokens, pos)?;
                fields.insert(Arc::from(field.as_str()), value);
                match tokens.get(*pos) {
                    Some(Token::RBracket) => {
                        *pos += 1;
                        break;
                    }
                    Some(Token::Comma) => *pos += 1,
                    other => return Err(format!("expected ',' or ']', got {:?}", other)),
                }
            }
            Ok(Value::record(fields))
        }
        Token::Ident(s) | Token::Keyword(s) => {
            let val = Value::Model(Arc::from(s.as_str()));
            *pos += 1;
            Ok(val)
        }
        other => Err(format!("expected value, got {:?}", other)),
    }
}

pub fn split_top_level(s: &str, delim: char) -> Vec<String> {
    let mut parts = Vec::new();
    let mut current = String::new();
    let mut depth: u32 = 0;
    let mut in_string = false;
    let chars: Vec<char> = s.chars().collect();
    let mut i = 0;

    while i < chars.len() {
        let c = chars[i];
        if in_string {
            if c == '\\' && i + 1 < chars.len() {
                current.push(c);
                current.push(chars[i + 1]);
                i += 2;
                continue;
            }
            if c == '"' {
                in_string = false;
            }
            current.push(c);
        } else if c == '"' {
            in_string = true;
            current.push(c);
        } else if c == '{' {
            depth += 1;
            current.push(c);
        } else if c == '}' {
            depth = depth.saturating_sub(1);
            current.push(c);
        } else if c == delim && depth == 0 {
            parts.push(current.trim().to_string());
            current = String::new();
        } else {
            current.push(c);
        }
        i += 1;
    }
    if !current.trim().is_empty() {
        parts.push(current.trim().to_string());
    }
    parts
}

pub fn parse_constant_value(s: &str) -> Option<Value> {
    let tokens = tokenize(s).ok()?;
    if tokens.is_empty() {
        return None;
    }
    let mut pos = 0;
    let value = parse_constant_value_from_tokens(&tokens, &mut pos).ok()?;
    if pos != tokens.len() {
        return None;
    }
    Some(value)
}

pub fn parse_cfg(input: &str) -> Result<TlcConfig, String> {
    let tokens = tokenize(input)?;
    let mut cfg = TlcConfig::new();
    let mut pos = 0;

    while pos < tokens.len() {
        match &tokens[pos] {
            Token::Keyword(kw) => match kw.as_str() {
                "INIT" => {
                    pos += 1;
                    let name = expect_ident(&tokens, &mut pos)?;
                    cfg.init = Some(Arc::from(name.as_str()));
                }
                "NEXT" => {
                    pos += 1;
                    let name = expect_ident(&tokens, &mut pos)?;
                    cfg.next = Some(Arc::from(name.as_str()));
                }
                "SPECIFICATION" => {
                    pos += 1;
                    let name = expect_ident(&tokens, &mut pos)?;
                    cfg.specification = Some(Arc::from(name.as_str()));
                }
                "CONSTANT" | "CONSTANTS" => {
                    pos += 1;
                    while pos < tokens.len() && !is_keyword(&tokens[pos]) {
                        let name = expect_ident(&tokens, &mut pos)?;
                        let name: Arc<str> = Arc::from(name.as_str());
                        if pos < tokens.len() && tokens[pos] == Token::Eq {
                            pos += 1;
                            let module = module_scope(&tokens, &mut pos);
                            let val = parse_constant_value_from_tokens(&tokens, &mut pos)?;
                            match module {
                                Some(module) => cfg.module_constants.push(ModuleScoped {
                                    name,
                                    module,
                                    replacement: val,
                                }),
                                None => cfg.constants.push((name, val)),
                            }
                        } else if pos < tokens.len() && tokens[pos] == Token::Substitute {
                            pos += 1;
                            let module = module_scope(&tokens, &mut pos);
                            let target: Arc<str> =
                                Arc::from(expect_ident(&tokens, &mut pos)?.as_str());
                            match module {
                                Some(module) => cfg.module_substitutions.push(ModuleScoped {
                                    name,
                                    module,
                                    replacement: target,
                                }),
                                None => cfg.substitutions.push((name, target)),
                            }
                        } else {
                            return Err(format!("expected '=' or '<-' after '{name}'"));
                        }
                    }
                }
                "INVARIANT" | "INVARIANTS" => {
                    pos += 1;
                    while pos < tokens.len() && !is_keyword(&tokens[pos]) {
                        let name = expect_ident(&tokens, &mut pos)?;
                        cfg.invariants.push(Arc::from(name.as_str()));
                    }
                }
                "PROPERTY" | "PROPERTIES" => {
                    pos += 1;
                    while pos < tokens.len() && !is_keyword(&tokens[pos]) {
                        let name = expect_ident(&tokens, &mut pos)?;
                        cfg.properties.push(Arc::from(name.as_str()));
                    }
                }
                "SYMMETRY" => {
                    pos += 1;
                    let name = expect_ident(&tokens, &mut pos)?;
                    cfg.symmetry = Some(Arc::from(name.as_str()));
                }
                "VIEW" => {
                    pos += 1;
                    let name = expect_ident(&tokens, &mut pos)?;
                    cfg.view = Some(Arc::from(name.as_str()));
                }
                "POSTCONDITION" | "POSTCONDITIONS" => {
                    pos += 1;
                    while pos < tokens.len() && !is_keyword(&tokens[pos]) {
                        let name = expect_ident(&tokens, &mut pos)?;
                        cfg.postconditions.push(Arc::from(name.as_str()));
                    }
                }
                directive @ ("_POSSIBLE" | "_PERIODIC") => {
                    return Err(format!("the directive {directive} is not supported"));
                }
                "ALIAS" | "_RL_REWARD" => {
                    let directive = kw.clone();
                    pos += 1;
                    let name = expect_ident(&tokens, &mut pos)?;
                    cfg.unsupported.push((directive, Arc::from(name.as_str())));
                }
                "CHECK_DEADLOCK" => {
                    pos += 1;
                    let name = expect_ident(&tokens, &mut pos)?;
                    match name.as_str() {
                        "TRUE" => cfg.check_deadlock = Some(true),
                        "FALSE" => cfg.check_deadlock = Some(false),
                        other => {
                            return Err(format!(
                                "CHECK_DEADLOCK expects TRUE or FALSE, got '{}'",
                                other
                            ));
                        }
                    }
                }
                "SYMBOLIC_INTEGERS" => {
                    pos += 1;
                    let name = expect_ident(&tokens, &mut pos)?;
                    match name.as_str() {
                        "TRUE" => cfg.symbolic_integers = Some(true),
                        "FALSE" => cfg.symbolic_integers = Some(false),
                        other => {
                            return Err(format!(
                                "SYMBOLIC_INTEGERS expects TRUE or FALSE, got '{}'",
                                other
                            ));
                        }
                    }
                }
                "CONSTRAINT" | "CONSTRAINTS" => {
                    pos += 1;
                    while pos < tokens.len() && !is_keyword(&tokens[pos]) {
                        let name = expect_ident(&tokens, &mut pos)?;
                        cfg.constraints.push(Arc::from(name.as_str()));
                    }
                }
                "ACTION_CONSTRAINT" | "ACTION_CONSTRAINTS" => {
                    pos += 1;
                    while pos < tokens.len() && !is_keyword(&tokens[pos]) {
                        let name = expect_ident(&tokens, &mut pos)?;
                        cfg.action_constraints.push(Arc::from(name.as_str()));
                    }
                }
                other => return Err(format!("unknown directive: {}", other)),
            },
            other => return Err(format!("expected directive keyword, got {:?}", other)),
        }
    }

    if cfg.specification.is_some() && (cfg.init.is_some() || cfg.next.is_some()) {
        return Err("SPECIFICATION and INIT/NEXT are mutually exclusive in cfg file".to_string());
    }

    Ok(cfg)
}

/// The `Module` of a `[Module]` scope at `pos`, which is then past it; `None`
/// (and `pos` unmoved) when `pos` holds none, as at a record value `[f |-> 1]`.
fn module_scope(tokens: &[Token], pos: &mut usize) -> Option<Arc<str>> {
    match tokens.get(*pos..*pos + 3) {
        Some([Token::LBracket, Token::Ident(module), Token::RBracket]) => {
            *pos += 3;
            Some(Arc::from(module.as_str()))
        }
        _ => None,
    }
}

fn expect_ident(tokens: &[Token], pos: &mut usize) -> Result<String, String> {
    if *pos >= tokens.len() {
        return Err("expected identifier, got end of input".to_string());
    }
    match &tokens[*pos] {
        Token::Ident(s) => {
            let name = s.clone();
            *pos += 1;
            Ok(name)
        }
        other => Err(format!("expected identifier, got {:?}", other)),
    }
}

/// The cfg directives that name a definition the search uses, each with that name.
fn named_definitions(cfg: &TlcConfig) -> impl Iterator<Item = (&'static str, &Arc<str>)> {
    fn tagged<'a>(
        directive: &'static str,
        names: &'a [Arc<str>],
    ) -> impl Iterator<Item = (&'static str, &'a Arc<str>)> {
        names.iter().map(move |name| (directive, name))
    }
    tagged("INIT", cfg.init.as_slice())
        .chain(tagged("NEXT", cfg.next.as_slice()))
        .chain(tagged("SPECIFICATION", cfg.specification.as_slice()))
        .chain(tagged("INVARIANT", &cfg.invariants))
        .chain(tagged("PROPERTY", &cfg.properties))
        .chain(tagged("CONSTRAINT", &cfg.constraints))
        .chain(tagged("ACTION_CONSTRAINT", &cfg.action_constraints))
        .chain(tagged("VIEW", cfg.view.as_slice()))
        .chain(tagged("POSTCONDITION", &cfg.postconditions))
        .chain(tagged("SYMMETRY", cfg.symmetry.as_slice()))
}

/// The error for the first cfg directive naming a definition that did not parse.
fn unparsed_directive(cfg: &TlcConfig, spec: &Spec) -> Option<String> {
    let mut named = named_definitions(cfg).chain(
        cfg.substitutions
            .iter()
            .map(|(_, target)| ("CONSTANT", target)),
    );
    named.find_map(|(directive, name)| {
        spec.unparsed_definition(name)
            .map(|unparsed| format!("{directive} {unparsed}"))
    })
}

/// The definition a cfg value for `name` becomes, which every use of `name` is
/// renamed to: a name no source identifier can have (`$`), so the module that
/// defines `name` keeps its own definition and no definition refers to itself.
fn value_definition_name(name: &Arc<str>) -> Arc<str> {
    Arc::from(format!("{name}{VALUE_DEFINITION_SUFFIX}"))
}

const VALUE_DEFINITION_SUFFIX: &str = "$value";

/// Whether `name` is a definition [`override_operators`] made for a cfg value
/// rather than one the spec declares.
pub fn is_value_definition(name: &str) -> bool {
    name.ends_with(VALUE_DEFINITION_SUFFIX)
}

const TARGET_SUFFIX: &str = "$cfg";

/// The copy of the definition `target` that a cfg substitution by `target` puts in
/// the place of another definition ([`separate_targets`]).
fn target_copy_name(target: &str) -> Arc<str> {
    Arc::from(format!("{target}{TARGET_SUFFIX}"))
}

/// `text` with each [`target_copy_name`] in it as the name of the definition it copies.
pub fn with_target_names(text: &str) -> String {
    text.replace(TARGET_SUFFIX, "")
}

/// Whether `name` is a [`target_copy_name`].
pub(crate) fn is_target_copy(name: &str) -> bool {
    name.ends_with(TARGET_SUFFIX)
}

/// Whether `name` is a definition that the root module sees, rather than one made for a cfg
/// value ([`is_value_definition`]), a copy of a cfg substitution's target, an abstract copy of
/// an instance's definition ([`crate::substitution::InstanceAbstraction::abstract_key`]), or
/// one that only an imported module uses ([`crate::ast::local_key`]).
pub fn is_declared_definition(name: &str) -> bool {
    !is_value_definition(name)
        && !crate::ast::is_local_key(name)
        && !is_target_copy(name)
        && !crate::substitution::InstanceAbstraction::is_abstract_key(name)
}

/// The `<-` lines of the cfg that hold: of several for one name, the last.
fn effective_substitutions(cfg: &TlcConfig) -> Vec<&(Arc<str>, Arc<str>)> {
    let last: BTreeMap<&Arc<str>, usize> = cfg
        .substitutions
        .iter()
        .enumerate()
        .map(|(index, (name, _))| (name, index))
        .collect();
    cfg.substitutions
        .iter()
        .enumerate()
        .filter(|(index, (name, _))| last.get(name) == Some(index))
        .map(|(_, substitution)| substitution)
        .collect()
}

/// TLC's error for a name that the cfg both replaces and puts in the place of another, as
/// `B` in `A <- B` with `B <- C`: whether `A` is `B` as the module defines it or `C` would
/// depend on which is done first. Of several lines for one name the last holds, and a
/// name that the caller gives a value is not replaced.
fn refuse_chained_substitutions(
    cfg: &TlcConfig,
    cli_constants: &[(Arc<str>, Value)],
) -> Result<(), String> {
    let given: BTreeSet<&Arc<str>> = cli_constants.iter().map(|(name, _)| name).collect();
    let applied: Vec<&(Arc<str>, Arc<str>)> = effective_substitutions(cfg)
        .into_iter()
        .filter(|(name, _)| !given.contains(name))
        .collect();
    let replaced: BTreeSet<&Arc<str>> = applied.iter().map(|(name, _)| name).collect();
    let chained = applied.iter().find(|(_, target)| replaced.contains(target));
    match chained {
        Some((name, target)) => Err(format!(
            "substitution '{name} <- {target}': '{target}' is itself replaced by a substitution of the cfg"
        )),
        None => Ok(()),
    }
}

/// The spec parsed again from `source` when the cfg substitutes an operator
/// (`Op <- Def` for an `Op` that is not a declared constant, or `Op = value`,
/// which makes the value the body of the definition, as TLC does; a `<-` for the
/// same `Op` wins), with every use of the definition of `Op` the root module sees
/// referring to `Def`, as TLC replaces that definition wherever it is used. When
/// `Def` is a declared constant with a value (in the cfg or `cli_constants`, the
/// last assignment winning), `Op <- Def` is taken as `Op = value` with that value,
/// so no name the constant could be captured by is involved. The modules inline
/// the operators they use as they are parsed, so the replacement has to be made
/// then. `spec` is the spec
/// parsed without it, which tells constants from operators and the arity each
/// operator takes; it is returned unchanged when the cfg substitutes only
/// constants. Call it before [`apply_config`], which then binds only the
/// substituted constants.
pub fn override_operators(
    cfg: &TlcConfig,
    spec: Spec,
    source: &str,
    spec_path: Option<&std::path::Path>,
    cli_constants: &[(Arc<str>, Value)],
) -> Result<Spec, String> {
    refuse_chained_substitutions(cfg, cli_constants)?;
    let root = crate::parser::parse_declarations(source)
        .map_err(|error| format!("parse error with the cfg's operator substitutions: {error}"))?;
    #[cfg(not(target_arch = "wasm32"))]
    let root = match spec_path {
        Some(spec_path) => crate::modules::link_nested_modules(root, spec_path),
        None => root,
    };
    let assigned: Vec<(Arc<str>, Value)> = cli_constants
        .iter()
        .chain(
            cfg.constants
                .iter()
                .filter(|(name, _)| !cli_constants.iter().any(|(cli, _)| cli == name)),
        )
        .cloned()
        .collect();
    let is_given = |name: &Arc<str>| cli_constants.iter().any(|(given, _)| given == name);
    let mut valued: Vec<(Arc<str>, Value)> = assigned
        .iter()
        .filter(|(name, _)| {
            !spec.constants.contains(name)
                && (cfg_definition(&spec.definitions, &spec.theorem_names, name).is_some()
                    || crate::parser::builtin_arity(name).is_some())
                && (is_given(name) || !cfg.substitutions.iter().any(|(other, _)| other == name))
        })
        .cloned()
        .collect();
    let replaced: Vec<(Arc<str>, Arc<str>)> = effective_substitutions(cfg)
        .into_iter()
        .filter(|(name, _)| !spec.constants.contains(name) && !is_given(name))
        .cloned()
        .chain(
            valued
                .iter()
                .map(|(name, _)| (name.clone(), value_definition_name(name))),
        )
        .collect();
    if replaced.is_empty() && cfg.module_substitutions.is_empty() && cfg.module_constants.is_empty()
    {
        return Ok(spec);
    }
    let arity = |name: &Arc<str>| match cfg_definition(&spec.definitions, &spec.theorem_names, name)
    {
        Some((params, _)) => Some(params.len()),
        None => crate::parser::builtin_arity(name),
    };
    let mut view = ModuleView::new(&root, crate::parser::module_name(source), spec_path);
    for (name, target) in replaced
        .iter()
        .filter(|(name, _)| !valued.iter().any(|(other, _)| other == name))
    {
        let Some(expected) = arity(name).filter(|_| !view.misses(name)) else {
            return Err(format!(
                "substitution '{name} <- {target}': '{name}' is neither a CONSTANT nor an operator that can be substituted"
            ));
        };
        let found = match target.as_ref() {
            "Nat" | "Int" | "BOOLEAN" | "STRING"
                if cfg_definition(&spec.definitions, &spec.theorem_names, target).is_none() =>
            {
                0
            }
            _ if spec.constants.contains(target) => 0,
            _ => match cfg_definition(&spec.definitions, &spec.theorem_names, target) {
                Some((params, _)) => params.len(),
                None => {
                    return Err(format!(
                        "substitution '{name} <- {target}': no definition '{target}'"
                    ));
                }
            },
        };
        if found != expected {
            return Err(format!(
                "substitution '{name} <- {target}': '{target}' must take as many arguments as '{name}' ({expected}), not {found}"
            ));
        }
    }
    let replaced: Vec<(Arc<str>, Arc<str>)> = replaced
        .into_iter()
        .map(|(name, target)| {
            let value = assigned
                .iter()
                .rev()
                .find(|(constant, _)| spec.constants.contains(&target) && *constant == target)
                .map(|(_, value)| value.clone())
                .or_else(|| standard_set(&spec, &target));
            match value {
                Some(value) => {
                    valued.push((name.clone(), value));
                    let renamed = value_definition_name(&name);
                    (name, renamed)
                }
                None => (name, target),
            }
        })
        .collect();
    if let Some(view) = cfg
        .view
        .as_ref()
        .filter(|view| valued.iter().any(|(name, _)| name == *view))
    {
        return Err(format!("the view function {view} cannot be a constant"));
    }
    let constant_valued = |directive: &Option<Arc<str>>| {
        directive
            .as_ref()
            .filter(|name| valued.iter().any(|(valued, _)| valued == *name))
            .cloned()
    };
    if let Some(init) = constant_valued(&cfg.init) {
        return Err(format!("the initial predicate {init} cannot be a constant"));
    }
    if let Some(next) = constant_valued(&cfg.next) {
        return Err(format!("the next state action {next} cannot be a constant"));
    }
    let mut overrides = crate::parser::OperatorOverrides::new();
    let mut unseen: Vec<(Arc<str>, Arc<str>)> = Vec::new();
    for (name, target) in replaced {
        if view.misses(&name) {
            if let Some(set) = set_of_numbers(&name) {
                for (_, value) in valued.iter_mut().filter(|(valued, _)| *valued == name) {
                    *value = set.clone();
                }
                unseen.push((name, target));
            }
            continue;
        }
        let home = view.root_home(&name);
        let replacement = view.replacement(&name, target, home);
        overrides.entry(name).or_default().push(replacement);
    }
    let scoped_values = add_module_scoped(cfg, &spec, &assigned, &mut view, &mut overrides)?;
    for (name, target) in unseen {
        let mut replacement = view.replacement_beside_root(&name, target);
        let scoped = overrides.entry(name).or_default();
        replacement
            .users
            .retain(|module| crate::parser::replacement_in(scoped, module).is_none());
        scoped.push(replacement);
    }
    let copied_targets = separate_targets(&spec, source, &view, &mut overrides);
    let has_scoped = overrides
        .values()
        .flatten()
        .any(|replaced| !replaced.names_for_root);
    let (mut overridden, _) = crate::parser::parse_root_with_overrides(source, &overrides)
        .map_err(|error| format!("parse error with the cfg's operator substitutions: {error}"))?;
    overridden.operator_overrides = overrides;
    match spec_path {
        #[cfg(not(target_arch = "wasm32"))]
        Some(spec_path) => crate::modules::merge_extended_declarations(&mut overridden, spec_path)?,
        _ => crate::scopes::separate_names(&mut overridden),
    }
    show_replacements(&mut overridden);
    for (name, value) in valued {
        let literal = Arc::new(Expr::Lit(value));
        let params = match overridden.definitions.get_mut(&name) {
            Some((params, body)) => {
                *body = literal.clone();
                params.clone()
            }
            None => match crate::parser::builtin_arity(&name) {
                Some(arity) => (1..=arity)
                    .map(|argument| format!("argument{argument}").into())
                    .collect(),
                None => continue,
            },
        };
        overridden.written_conjuncts.remove(&name);
        overridden
            .definitions
            .insert(value_definition_name(&name), (params, literal));
    }
    for target in copied_targets {
        let copy = target_copy_name(&target);
        if let Some(conjuncts) = overridden.written_conjuncts.get(&target).cloned() {
            overridden.written_conjuncts.insert(copy.clone(), conjuncts);
        }
        if let Some(definition) = overridden.definitions.get(&target).cloned() {
            overridden.definitions.insert(copy, definition);
        }
    }
    if has_scoped {
        restore_named_definitions(&mut overridden, source, spec_path)?;
    }
    for scoped in scoped_values {
        let literal = Arc::new(Expr::Lit(scoped.value));
        overridden
            .definitions
            .insert(scoped.definition, (scoped.params, literal));
    }
    Ok(overridden)
}

/// The body of a definition with `params` that a cfg replacement by `target`
/// gives it.
pub(crate) fn replacement_call(target: &Arc<str>, params: &[Arc<str>]) -> Expr {
    match params.is_empty() {
        true => Expr::Var(target.clone()),
        false => Expr::FnCall(
            target.clone(),
            params.iter().cloned().map(Expr::Var).collect(),
        ),
    }
}

/// Gives each definition the root sees that a cfg substitution without a module
/// replaces the replacement as its body, so a directive that names it (`INIT
/// Op`) means the replacement. The module that writes it keeps the body as
/// written, for the instances of that module that TLC does not replace it in.
fn show_replacements(overridden: &mut Spec) {
    let shown: Vec<(Arc<str>, Arc<str>)> = overridden
        .operator_overrides
        .iter()
        .filter_map(|(name, replacements)| {
            let replaced = replacements.iter().find(|r| r.names_for_root)?;
            Some((name.clone(), replaced.target.clone()))
        })
        .collect();
    for (name, target) in shown {
        if let Some((params, body)) = overridden.definitions.get_mut(&name) {
            *body = Arc::new(replacement_call(&target, params));
            overridden.written_conjuncts.remove(&name);
        }
    }
}

/// Points each of `overrides` at a copy of its target, which is the one the root sees, when the
/// target's name is written anywhere but in its definition: where the replaced one is used, the
/// name can be that of another definition, a constant, a variable, a parameter or a bound name.
/// In a specification with a side effect every target without parameters is copied: TLC walks it
/// as it is written where it replaces another, and uses its value elsewhere.
/// Returns the targets to copy.
fn separate_targets(
    spec: &Spec,
    source: &str,
    view: &ModuleView,
    overrides: &mut crate::parser::OperatorOverrides,
) -> BTreeSet<Arc<str>> {
    let repeated = view.repeated_names(source);
    let mut copied = BTreeSet::new();
    for replaced in overrides.values_mut().flatten() {
        let target = replaced.target.clone();
        let is_walked = spec.has_side_effect()
            && (spec.definitions.get(&target)).is_some_and(|(params, _)| params.is_empty());
        let is_repeated = (repeated.as_ref()).is_none_or(|repeated| repeated.contains(&target));
        if is_walked || is_repeated && spec.definitions.contains_key(&target) {
            replaced.target = target_copy_name(&target);
            copied.insert(target);
        }
    }
    copied
}

/// Gives back their own bodies to the root's definitions that only a cfg
/// substitution scoped to a module replaces: TLC replaces the body of such a
/// definition for its uses, so a directive naming it (`INVARIANT Op`, `INIT
/// Op`) still means the definition as written, with the uses in it replaced.
/// They are taken from the spec parsed again with the uses replaced and no
/// definition.
fn restore_named_definitions(
    overridden: &mut Spec,
    source: &str,
    spec_path: Option<&std::path::Path>,
) -> Result<(), String> {
    let restored: Vec<Arc<str>> = overridden
        .operator_overrides
        .iter()
        .filter(|(_, replacements)| !replacements.iter().any(|r| r.names_for_root))
        .map(|(name, _)| name.clone())
        .collect();
    let uses_only: crate::parser::OperatorOverrides = overridden
        .operator_overrides
        .iter()
        .map(|(name, replacements)| {
            let replacements = replacements
                .iter()
                .map(|replaced| crate::parser::Override {
                    home: match replaced.names_for_root || !restored.contains(name) {
                        true => replaced.home.clone(),
                        false => None,
                    },
                    ..replaced.clone()
                })
                .collect();
            (name.clone(), replacements)
        })
        .collect();
    let (mut written, _) = crate::parser::parse_root_with_overrides(source, &uses_only)
        .map_err(|error| format!("parse error with the cfg's operator substitutions: {error}"))?;
    written.operator_overrides = uses_only;
    match spec_path {
        #[cfg(not(target_arch = "wasm32"))]
        Some(spec_path) => {
            let merge = crate::modules::MergeOf::WrittenRoot;
            crate::modules::merge_declarations_as(&mut written, merge, spec_path)?
        }
        _ => crate::scopes::separate_names(&mut written),
    }
    for name in restored {
        if let Some(definition) = written.definitions.get(&name) {
            overridden
                .definitions
                .insert(name.clone(), definition.clone());
            let used = crate::eval::used_names(&definition.1).into_iter().collect();
            add_used_parts(used, &written, overridden);
        }
    }
    Ok(())
}

/// Gives `spec` the definitions and named instances among `names`, and those that they use,
/// directly or through others, that only `written`, another reading of it, has: the keys of
/// what a merge copies from an instanced module are of that merge.
pub(crate) fn add_used_parts(names: Vec<Arc<str>>, written: &Spec, spec: &mut Spec) {
    let mut pending = names;
    while let Some(used) = pending.pop() {
        if let Some(definition) = written.definitions.get(&used)
            && !spec.definitions.contains_key(&used)
        {
            pending.extend(crate::eval::used_names(&definition.1));
            spec.definitions.insert(used.clone(), definition.clone());
        }
        let is_used = |instance: &&crate::ast::InstanceDecl| instance.alias.as_ref() == Some(&used);
        if let Some(instance) = written.instances.iter().find(is_used)
            && !spec.instances.iter().any(|instance| is_used(&instance))
        {
            let withs = instance.substitutions.iter();
            pending.extend(withs.flat_map(|(_, with)| crate::eval::used_names(with)));
            spec.instances.push(instance.clone());
        }
    }
}

/// A cfg value given to the definition of `name` a module sees
/// (`name = [M] value`), held by the definition `definition`.
struct ScopedValue {
    definition: Arc<str>,
    params: Vec<Arc<str>>,
    value: Value,
}

fn scoped_value(definition: Arc<str>, arity: usize, value: Value) -> ScopedValue {
    ScopedValue {
        definition,
        params: (0..arity).map(|i| Arc::from(format!("p{i}"))).collect(),
        value,
    }
}

/// The definition a cfg value for the definition of `name` in `home` becomes.
fn scoped_value_definition_name(name: &str, home: Option<&Arc<str>>) -> Arc<str> {
    match home {
        Some(home) => Arc::from(format!("{name}${home}{VALUE_DEFINITION_SUFFIX}")),
        None => Arc::from(format!("{name}{VALUE_DEFINITION_SUFFIX}")),
    }
}

/// One cfg directive scoped to a module, `name <- [M] Def` (`substitution`)
/// or `name = [M] value`, that replaces the definition of `name` in `home` by
/// `target`, with the value `target` holds for a value; `rank` is the place of
/// `M` in the order TLC processes the modules.
struct ScopedDirective {
    name: Arc<str>,
    home: Option<Arc<str>>,
    substitution: bool,
    rank: usize,
    target: Arc<str>,
    value: Option<ScopedValue>,
}

/// Adds the cfg's substitutions scoped to a module, `name <- [M] Def` and
/// `name = [M] value`, to `overrides`, as TLC applies them: the definition of
/// `name` that `M` sees is replaced wherever it is used, by `Def`, a definition
/// the root module sees, or by the value. A definition that also has a
/// substitution without a module keeps that one for its uses, and shows the
/// scoped one only through `I!name` of an instance (see
/// [`crate::parser::scoped_replacement_in`]). Of the directives that
/// replace the same definition, a `<-` wins over a `=`, then the one whose `M`
/// TLC processes last, as TLC applies them module by module, a module after
/// those it extends or instances, then the last in the cfg. An unknown `M`, or a `name` `M`
/// does not define, is an error for `<-` and ignored for `=`, as in TLC.
fn add_module_scoped(
    cfg: &TlcConfig,
    spec: &Spec,
    assigned: &[(Arc<str>, Value)],
    view: &mut ModuleView,
    overrides: &mut crate::parser::OperatorOverrides,
) -> Result<Vec<ScopedValue>, String> {
    let mut directives = Vec::new();
    for scoped in &cfg.module_substitutions {
        let (name, module, target) = (&scoped.name, &scoped.module, &scoped.replacement);
        let directive = format!("substitution '{name} <- [{module}] {target}'");
        if !view.contains(module) {
            return Err(format!(
                "{directive}: the module name {module} is not a module in the specification"
            ));
        }
        let Some((home, expected)) = view.scoped_home(module, name) else {
            return Err(format!(
                "In the configuration file, the identifier {name} does not appear in the specification."
            ));
        };
        let substituted = cfg
            .substitutions
            .iter()
            .rev()
            .find(|(constant, _)| constant == target && spec.constants.contains(target))
            .map(|(_, definition)| definition);
        let constant_value = spec
            .constants
            .contains(target)
            .then(|| {
                assigned
                    .iter()
                    .rev()
                    .find(|(constant, _)| constant == target)
            })
            .flatten();
        let found = match (target.as_ref(), substituted) {
            _ if constant_value.is_some() => Some(0),
            (_, Some(definition)) => {
                cfg_definition(&spec.definitions, &spec.theorem_names, definition)
                    .map(|(params, _)| params.len())
            }
            ("Nat" | "Int" | "BOOLEAN" | "STRING", _)
                if cfg_definition(&spec.definitions, &spec.theorem_names, target).is_none() =>
            {
                Some(0)
            }
            _ if spec.constants.contains(target) => {
                return Err(format!(
                    "{directive}: a constant without a value as the replacement is not supported"
                ));
            }
            _ => cfg_definition(&spec.definitions, &spec.theorem_names, target)
                .map(|(params, _)| params.len()),
        };
        let Some(found) = found else {
            return Err(format!("{directive}: no definition '{target}'"));
        };
        if found != expected {
            return Err(format!(
                "{directive}: '{target}' must take as many arguments as '{name}' ({expected}), not {found}"
            ));
        }
        let constant_value = constant_value.map(|(_, value)| value.clone());
        let set = || standard_set(spec, substituted.unwrap_or(target));
        let (target, value) = match (constant_value.or_else(set), substituted) {
            (Some(value), _) => {
                let definition = scoped_value_definition_name(name, home.as_ref());
                let value = scoped_value(definition.clone(), expected, value);
                (definition, Some(value))
            }
            (None, Some(definition)) => (definition.clone(), None),
            (None, None) => (target.clone(), None),
        };
        directives.push(ScopedDirective {
            name: name.clone(),
            home,
            substitution: true,
            rank: view.rank(module),
            target,
            value,
        });
    }
    for scoped in &cfg.module_constants {
        let (name, module) = (&scoped.name, &scoped.module);
        if !view.contains(module) {
            continue;
        }
        let Some((Some(home), arity)) = view.scoped_home(module, name) else {
            continue;
        };
        let home = Some(home);
        let definition = scoped_value_definition_name(name, home.as_ref());
        let value = scoped_value(definition.clone(), arity, scoped.replacement.clone());
        directives.push(ScopedDirective {
            name: name.clone(),
            home,
            substitution: false,
            rank: view.rank(module),
            target: definition,
            value: Some(value),
        });
    }
    let mut winners: Vec<ScopedDirective> = Vec::new();
    for directive in directives {
        match winners
            .iter_mut()
            .find(|winner| winner.name == directive.name && winner.home == directive.home)
        {
            Some(winner)
                if (directive.substitution, directive.rank)
                    >= (winner.substitution, winner.rank) =>
            {
                *winner = directive
            }
            Some(_) => {}
            None => winners.push(directive),
        }
    }
    let mut values = Vec::new();
    for winner in winners {
        values.extend(winner.value);
        let replacement = view.scoped_replacement(&winner.name, winner.target, winner.home);
        overrides.entry(winner.name).or_default().push(replacement);
    }
    Ok(values)
}

/// The modules nested in `module` that see `name` in one around them.
fn nested_capturing(module: &Spec, name: &str) -> Vec<Arc<str>> {
    module
        .nested_modules
        .values()
        .flat_map(|nested| {
            let own = nested
                .nested
                .as_ref()
                .filter(|scope| scope.captured.contains(name))
                .map(|scope| scope.path.clone());
            own.into_iter().chain(nested_capturing(nested, name))
        })
        .collect()
}

/// The root module and the modules of its spec, as far as a cfg substitution
/// needs them: which definition of an operator each module sees.
struct ModuleView<'a> {
    root: &'a Spec,
    root_name: Option<Arc<str>>,
    #[cfg(not(target_arch = "wasm32"))]
    modules: Option<crate::modules::SpecModules>,
}

impl<'a> ModuleView<'a> {
    fn new(
        root: &'a Spec,
        root_name: Option<Arc<str>>,
        spec_path: Option<&'a std::path::Path>,
    ) -> Self {
        Self {
            root,
            root_name,
            #[cfg(not(target_arch = "wasm32"))]
            modules: spec_path.map(|path| crate::modules::SpecModules::new(root, path)),
        }
    }

    fn is_root(&self, module: &str) -> bool {
        self.root_name.as_deref() == Some(module)
    }

    /// The place of `module` in the order TLC processes the modules of the
    /// spec, the root last.
    fn rank(&self, module: &str) -> usize {
        if self.is_root(module) {
            return usize::MAX;
        }
        #[cfg(not(target_arch = "wasm32"))]
        if let Some(rank) = self
            .modules
            .as_ref()
            .and_then(|modules| modules.rank(module))
        {
            return rank;
        }
        0
    }

    fn contains(&self, module: &str) -> bool {
        #[cfg(not(target_arch = "wasm32"))]
        let among_modules = self
            .modules
            .as_ref()
            .is_some_and(|modules| modules.contains(module));
        #[cfg(target_arch = "wasm32")]
        let among_modules = false;
        self.is_root(module) || among_modules
    }

    /// The module holding the definition of `name` the root module sees.
    fn root_home(&mut self, name: &str) -> Option<Arc<str>> {
        if self.root.definitions.contains_key(name) {
            return self.root_name.clone();
        }
        #[cfg(not(target_arch = "wasm32"))]
        if let (Some(modules), Some(root_name)) = (&mut self.modules, &self.root_name) {
            return modules.home_seen_by_root(self.root, root_name, name);
        }
        None
    }

    /// Whether the root module sees no definition of `name`, not even the built-in one of
    /// a standard module.
    fn misses(&mut self, name: &str) -> bool {
        if self.root.definitions.contains_key(name) {
            return false;
        }
        #[cfg(not(target_arch = "wasm32"))]
        if let (Some(modules), Some(root_name)) = (&mut self.modules, &self.root_name) {
            return !modules.root_imports(self.root, root_name, name);
        }
        false
    }

    /// The names that `source`, the text of the root module, and those of the modules of the spec
    /// have more than once together, or `None` when one cannot be read.
    fn repeated_names(&self, source: &str) -> Option<BTreeSet<Arc<str>>> {
        #[cfg(not(target_arch = "wasm32"))]
        let texts = match &self.modules {
            Some(modules) => modules.texts()?,
            None => Vec::new(),
        };
        #[cfg(target_arch = "wasm32")]
        let texts: Vec<String> = Vec::new();
        let mut seen = BTreeSet::new();
        let mut repeated = BTreeSet::new();
        for text in std::iter::once(source).chain(texts.iter().map(String::as_str)) {
            for token in crate::lexer::Lexer::new(text).tokenize().ok()? {
                if let crate::lexer::Token::Ident(name) = token
                    && !seen.insert(name.clone())
                {
                    repeated.insert(name);
                }
            }
        }
        Some(repeated)
    }

    /// The definitions of `name` that `module` reaches, nearest first, per
    /// [`crate::modules::SpecModules::definition_chain`].
    fn chain(&mut self, module: &str, name: &str) -> Vec<Option<Arc<str>>> {
        #[cfg(not(target_arch = "wasm32"))]
        if let Some(modules) = self.modules.as_mut() {
            return match &self.root_name {
                Some(root_name) if root_name.as_ref() == module => {
                    modules.root_definition_chain(self.root, root_name, name)
                }
                _ => modules.definition_chain(module, name),
            };
        }
        let root_constant = self.root.constants.iter().any(|c| c.as_ref() == name);
        match () {
            _ if !self.is_root(module) || root_constant => Vec::new(),
            _ if self.root.definitions.contains_key(name) => vec![self.root_name.clone()],
            _ if crate::parser::builtin_arity(name).is_some() => vec![None],
            _ => Vec::new(),
        }
    }

    /// The definition of `name` that `module` sees, the module holding it
    /// (`None` for a built-in operator), and its number of parameters; `None`
    /// when `module` sees no such definition or declares `name` a constant.
    fn scoped_home(&mut self, module: &str, name: &str) -> Option<(Option<Arc<str>>, usize)> {
        let chain = self.chain(module, name);
        let home = chain.first()?.clone();
        let written = chain.last()?.clone();
        self.definition_arity(written, name)
            .map(|arity| (home, arity))
    }

    fn definition_arity(&mut self, home: Option<Arc<str>>, name: &str) -> Option<usize> {
        match &home {
            None => crate::parser::builtin_arity(name),
            Some(home) if self.is_root(home) => self
                .root
                .definitions
                .get(name)
                .map(|(params, _)| params.len()),
            #[cfg(not(target_arch = "wasm32"))]
            Some(home) => self
                .modules
                .as_mut()
                .and_then(|modules| modules.parameter_count(home, name)),
            #[cfg(target_arch = "wasm32")]
            Some(_) => None,
        }
    }

    fn sees_from_root(&mut self, name: &str, home: Option<&Arc<str>>) -> bool {
        !self.root.constants.iter().any(|c| c.as_ref() == name)
            && self.root_home(name).as_ref() == home
    }

    fn reaches_from_root(&mut self, name: &str, home: &Option<Arc<str>>) -> bool {
        match self.root_name.clone() {
            Some(root_name) => self.chain(&root_name, name).contains(home),
            None => false,
        }
    }

    /// Adds to `users` the modules that see `name` in one of them around them.
    fn add_capturing(&mut self, name: &str, users: &mut BTreeSet<Arc<str>>) {
        let mut capturing = nested_capturing(self.root, name);
        #[cfg(not(target_arch = "wasm32"))]
        if let Some(modules) = self.modules.as_mut() {
            capturing.retain(|module| !modules.contains(module));
            capturing.extend(modules.capturing(name));
        }
        capturing.sort_by_key(|module| module.matches('!').count());
        for module in capturing {
            if module
                .rsplit_once('!')
                .is_some_and(|(outer, _)| users.contains(outer))
            {
                users.insert(module);
            }
        }
    }

    /// Makes each module that sees the built-in `name` of the module around it one of
    /// `users` exactly when that module is.
    #[cfg(not(target_arch = "wasm32"))]
    fn follow_modules_around(&mut self, name: &str, users: &mut BTreeSet<Arc<str>>) {
        if let Some(modules) = self.modules.as_mut()
            && crate::parser::builtin_arity(name).is_some()
        {
            for module in modules.seeing_around(name) {
                let outer = module.rsplit_once('!').map(|(outer, _)| outer);
                if outer.is_some_and(|outer| users.contains(outer)) {
                    users.insert(module);
                } else {
                    users.remove(&module);
                }
            }
        }
    }

    /// The replacement of the definition of `name` in `home` by `target` that a
    /// cfg substitution scoped to a module makes: as in TLC, it replaces the
    /// definition's body, so it reaches every module whose definition of `name`
    /// is that one or a copy of it.
    fn scoped_replacement(
        &mut self,
        name: &Arc<str>,
        target: Arc<str>,
        home: Option<Arc<str>>,
    ) -> crate::parser::Override {
        #[cfg(not(target_arch = "wasm32"))]
        let mut users = match self.modules.as_mut() {
            Some(modules) => modules.reaching(name, home.as_ref()),
            None => BTreeSet::new(),
        };
        #[cfg(target_arch = "wasm32")]
        let mut users = BTreeSet::new();
        let reaches_root = self.reaches_from_root(name, &home);
        if let Some(root_name) = &self.root_name {
            users.remove(root_name);
            if reaches_root {
                users.insert(root_name.clone());
            }
        }
        self.add_capturing(name, &mut users);
        #[cfg(not(target_arch = "wasm32"))]
        self.follow_modules_around(name, &mut users);
        crate::parser::Override {
            target,
            home,
            users,
            names_for_root: false,
        }
    }

    /// The replacement by `target` of the built-in `name`, which the root module does not
    /// see, in every other module that sees it or has a copy of it.
    fn replacement_beside_root(
        &mut self,
        name: &Arc<str>,
        target: Arc<str>,
    ) -> crate::parser::Override {
        let seeing = self.replacement(name, target.clone(), None).users;
        let mut replacement = self.scoped_replacement(name, target, None);
        replacement.users.extend(seeing);
        if let Some(root_name) = &self.root_name {
            replacement.users.remove(root_name);
        }
        #[cfg(not(target_arch = "wasm32"))]
        self.follow_modules_around(name, &mut replacement.users);
        replacement
    }

    /// The replacement of the definition of `name` in `home` by `target`, used
    /// by every module that sees that definition.
    fn replacement(
        &mut self,
        name: &Arc<str>,
        target: Arc<str>,
        home: Option<Arc<str>>,
    ) -> crate::parser::Override {
        let seen_by_root = self.sees_from_root(name, home.as_ref());
        #[cfg(not(target_arch = "wasm32"))]
        let mut users = match self.modules.as_mut() {
            Some(modules) => modules.users(name, home.as_ref()),
            None => BTreeSet::new(),
        };
        #[cfg(target_arch = "wasm32")]
        let mut users = BTreeSet::new();
        if let Some(root_name) = &self.root_name {
            users.remove(root_name);
            if seen_by_root {
                users.insert(root_name.clone());
            }
        }
        self.add_capturing(name, &mut users);
        #[cfg(not(target_arch = "wasm32"))]
        self.follow_modules_around(name, &mut users);
        crate::parser::Override {
            target,
            home,
            users,
            names_for_root: seen_by_root,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConfigError {
    UnparsedDefinition(String),
    Invalid(String),
    Postcondition(String),
}

impl std::fmt::Display for ConfigError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ConfigError::UnparsedDefinition(message)
            | ConfigError::Invalid(message)
            | ConfigError::Postcondition(message) => write!(f, "{message}"),
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn temporal_instances(spec: &Spec, checker_config: &CheckerConfig) -> InstanceDefinitions {
    let resolution = match &checker_config.spec_path {
        Some(spec_path) if !spec.instances.is_empty() => {
            crate::checker::resolve_spec_instances(spec, spec_path, true)
        }
        _ => return InstanceDefinitions::default(),
    };
    let failure = |message: String| InstanceDefinitions {
        resolution_error: Some(message),
        ..InstanceDefinitions::default()
    };
    match resolution {
        Ok(Ok((resolved, parameterized, _))) => {
            let unresolved = spec
                .instances
                .iter()
                .filter_map(|instance| {
                    let alias = instance.alias.clone()?;
                    let missing =
                        !resolved.contains_key(&alias) && !parameterized.contains_key(&alias);
                    missing.then(|| {
                        let error =
                            crate::modules::ModuleError::NotFound(instance.module_name.clone());
                        (alias, error.describe(&instance.module_name))
                    })
                })
                .collect();
            InstanceDefinitions {
                resolved,
                parameterized,
                resolution_error: None,
                unresolved,
            }
        }
        Ok(Err(error)) => failure(format!("could not resolve instances: {error:?}")),
        Err(crate::checker::PrepareSpecError::ModuleParse(message)) => failure(message),
        Err(crate::checker::PrepareSpecError::InstanceError(error)) => failure(error.to_string()),
        Err(error) => failure(format!("could not resolve instances: {error:?}")),
    }
}

#[cfg(target_arch = "wasm32")]
fn temporal_instances(_: &Spec, _: &CheckerConfig) -> InstanceDefinitions {
    InstanceDefinitions::default()
}

pub fn apply_config(
    cfg: &TlcConfig,
    spec: &mut Spec,
    domains: &mut Env,
    checker_config: &mut CheckerConfig,
    cli_constants: &[(Arc<str>, Value)],
    cli_symmetry: &[Arc<str>],
    cli_allow_deadlock: bool,
) -> Result<Vec<String>, String> {
    apply_config_checked(
        cfg,
        spec,
        domains,
        checker_config,
        cli_constants,
        cli_symmetry,
        cli_allow_deadlock,
    )
    .map_err(|error| error.to_string())
}

pub fn apply_config_checked(
    cfg: &TlcConfig,
    spec: &mut Spec,
    domains: &mut Env,
    checker_config: &mut CheckerConfig,
    cli_constants: &[(Arc<str>, Value)],
    cli_symmetry: &[Arc<str>],
    cli_allow_deadlock: bool,
) -> Result<Vec<String>, ConfigError> {
    if let Some(error) = unparsed_directive(cfg, spec) {
        return Err(ConfigError::UnparsedDefinition(error));
    }
    let warnings = apply_parsed_config(
        cfg,
        spec,
        domains,
        checker_config,
        cli_constants,
        cli_symmetry,
        cli_allow_deadlock,
    )
    .map_err(ConfigError::Invalid)?;
    let searches = !spec.vars.is_empty()
        || cfg.specification.is_some()
        || cfg.init.is_some()
        || cfg.next.is_some();
    checker_config.postconditions = cfg
        .postconditions
        .iter()
        .filter(|_| searches)
        .map(|name| postcondition(spec, name))
        .collect::<Result<_, _>>()?;
    Ok(warnings)
}

fn postcondition(spec: &Spec, name: &Arc<str>) -> Result<Postcondition, ConfigError> {
    match cfg_definition(&spec.definitions, &spec.theorem_names, name) {
        Some((params, expr)) if params.is_empty() => Ok(Postcondition {
            name: name.clone(),
            expr: (**expr).clone(),
        }),
        Some(_) => Err(ConfigError::Postcondition(format!(
            "POSTCONDITION definition '{name}' must have zero parameters"
        ))),
        None => Err(ConfigError::Postcondition(format!(
            "POSTCONDITION definition '{name}' not found in spec"
        ))),
    }
}

/// The set that `Nat` or `Int` is in the standard modules.
fn set_of_numbers(name: &str) -> Option<Value> {
    match name {
        "Nat" => Some(Value::IntSet(crate::ast::IntDomain::Nat)),
        "Int" => Some(Value::IntSet(crate::ast::IntDomain::Int)),
        _ => None,
    }
}

/// The set that the cfg means by the replacement `name`: that of a standard module, if `spec`
/// has no other meaning of the name.
fn standard_set(spec: &Spec, name: &Arc<str>) -> Option<Value> {
    let is_own = spec.constants.contains(name)
        || cfg_definition(&spec.definitions, &spec.theorem_names, name).is_some();
    set_of_numbers(name).filter(|_| !is_own)
}

/// Whether `name` is a built-in set that `spec` does not declare as a constant: a value for
/// `Nat` or `Int` replaces the operator ([`override_operators`]) and one for `BOOLEAN` or
/// `STRING` is ignored, as in TLC, so none of them is a value of a constant.
pub fn is_replaced_set(spec: &Spec, name: &str) -> bool {
    matches!(name, "Nat" | "Int" | "BOOLEAN" | "STRING")
        && !spec
            .constants
            .iter()
            .any(|constant| constant.as_ref() == name)
}

/// `spec` with `value` for the operator `name`, if [`override_operators`] gave it another one.
pub fn with_operator_value(spec: &Spec, name: &str, value: &Value) -> Spec {
    let mut spec = spec.clone();
    if let Some((_, body)) = spec
        .definitions
        .get_mut(&value_definition_name(&name.into()))
    {
        *body = Arc::new(Expr::Lit(value.clone()));
    }
    spec
}

/// `spec` with the operators replaced that `cli_constants` give a value to, for a spec without
/// a cfg ([`override_operators`]).
pub fn override_operators_without_cfg(
    spec: Spec,
    source: &str,
    spec_path: Option<&std::path::Path>,
    cli_constants: &[(Arc<str>, Value)],
) -> Result<Spec, String> {
    let replaces = |(name, _): &(Arc<str>, Value)| {
        !spec.constants.contains(name) && crate::parser::builtin_arity(name).is_some()
    };
    match cli_constants.iter().any(replaces) {
        true => override_operators(&parse_cfg("")?, spec, source, spec_path, cli_constants),
        false => Ok(spec),
    }
}

fn apply_parsed_config(
    cfg: &TlcConfig,
    spec: &mut Spec,
    domains: &mut Env,
    checker_config: &mut CheckerConfig,
    cli_constants: &[(Arc<str>, Value)],
    cli_symmetry: &[Arc<str>],
    cli_allow_deadlock: bool,
) -> Result<Vec<String>, String> {
    let mut warnings = Vec::new();

    let mut seen_constants: Vec<&Arc<str>> = Vec::new();
    for (name, val) in &cfg.constants {
        if seen_constants.iter().any(|n| **n == *name) {
            warnings.push(format!(
                "duplicate CONSTANT '{}' in cfg file (last value wins)",
                name
            ));
        } else {
            seen_constants.push(name);
        }
        if cli_constants.iter().any(|(n, _)| n == name) {
            continue;
        }
        if spec.vars.contains(name) {
            warnings.push(format!(
                "the cfg gives a value to '{name}', which is a variable, so it is ignored"
            ));
            continue;
        }
        if !is_replaced_set(spec, name) {
            domains.insert(name.clone(), val.clone());
        }
    }

    for (name, target) in &cfg.substitutions {
        if cli_constants.iter().any(|(n, _)| n == name)
            || spec.operator_overrides.contains_key(name)
        {
            continue;
        }
        if cfg.constants.iter().any(|(n, _)| n == name) {
            warnings.push(format!(
                "CONSTANT '{name}' is both assigned and substituted in cfg file (the substitution '{name} <- {target}' wins)"
            ));
        }
        if spec.theorem_names.contains(target) {
            return Err(format!(
                "substitution '{name} <- {target}': no definition '{target}'"
            ));
        }
        domains.remove(name);
        spec.constant_substitutions.retain(|(n, _)| n != name);
        spec.constant_substitutions
            .push((name.clone(), target.clone()));
    }
    define_varying_constants(spec, checker_config);

    let cfg_defines_behavior =
        cfg.specification.is_some() || cfg.init.is_some() || cfg.next.is_some();
    let discards_parsed_temporal = cfg_defines_behavior
        && cfg.specification.is_none()
        && spec
            .specification_names
            .iter()
            .filter_map(|name| spec.definitions.get(name))
            .any(|(_, body)| crate::ast::expr_contains_temporal(body));
    if discards_parsed_temporal {
        warnings.push(
            "fairness and temporal formulas in the module's *Spec definitions are not applied: \
             the cfg defines the behavior with INIT/NEXT, which (as in TLC) has no fairness. \
             Use SPECIFICATION <name> to check under that definition's fairness, and PROPERTY \
             for the properties to check"
                .to_string(),
        );
    }
    if cfg_defines_behavior {
        spec.fairness.clear();
        spec.liveness_properties.clear();
        spec.quantified_fairness.clear();
        spec.temporal_assumptions.clear();
        spec.specification_names.clear();
    }

    if let Some(ref init_name) = cfg.init {
        if spec.vars.is_empty() {
            return Err(format!(
                "the initial predicate {init_name} cannot be a constant"
            ));
        }
        match cfg_definition(&spec.definitions, &spec.theorem_names, init_name.as_ref()) {
            Some((params, expr)) if params.is_empty() => {
                spec.init = Some((**expr).clone());
            }
            Some(_) => {
                return Err(format!(
                    "INIT definition '{}' must have zero parameters",
                    init_name
                ));
            }
            None => {
                return Err(format!("INIT definition '{}' not found in spec", init_name));
            }
        }
    }

    if let Some(ref next_name) = cfg.next {
        if spec.vars.is_empty() {
            return Err(format!(
                "the next state action {next_name} cannot be a constant"
            ));
        }
        match cfg_definition(&spec.definitions, &spec.theorem_names, next_name.as_ref()) {
            Some((params, expr)) if params.is_empty() => {
                spec.next = Some((**expr).clone());
            }
            Some(_) => {
                return Err(format!(
                    "NEXT definition '{}' must have zero parameters",
                    next_name
                ));
            }
            None => {
                return Err(format!("NEXT definition '{}' not found in spec", next_name));
            }
        }
    }

    if let Some(ref spec_name) = cfg.specification {
        let checks_liveness = !cfg.properties.is_empty() || checker_config.check_liveness;
        let spec_warnings =
            resolve_specification(spec_name, spec, checks_liveness, checker_config)?;
        warnings.extend(spec_warnings);
    } else if !cfg.properties.is_empty() {
        warnings.extend(read_module_behavior(spec, checker_config, &cfg.properties));
        if checker_config.liveness_engine == LivenessEngine::Legacy {
            warnings.extend(unapplied_assumptions_warning(spec, "the module's *Spec"));
        }
    }

    if cfg.invariants.is_empty() {
        let used_otherwise: Vec<Arc<str>> = named_definitions(cfg)
            .map(|(_, name)| name)
            .chain(cfg.unsupported.iter().map(|(_, name)| name))
            .flat_map(|name| {
                let replacing = replacing_definition(name, &spec.operator_overrides);
                [name.clone(), replacing]
            })
            .collect();
        leave_out_invariants(spec, &used_otherwise);
        warnings.extend(detected_invariants_warning(spec));
    } else {
        checker_config.cfg_invariants = true;
        let mut new_invariants = Vec::new();
        let mut new_names = Vec::new();
        for inv_name in &cfg.invariants {
            match cfg_definition(&spec.definitions, &spec.theorem_names, inv_name.as_ref()) {
                Some((params, expr)) if params.is_empty() => {
                    new_invariants.push((**expr).clone());
                    new_names.push(Some(inv_name.clone()));
                }
                Some(_) => {
                    return Err(format!(
                        "INVARIANT definition '{}' must have zero parameters",
                        inv_name
                    ));
                }
                None => {
                    return Err(format!(
                        "INVARIANT definition '{}' not found in spec",
                        inv_name
                    ));
                }
            }
        }
        spec.invariants = new_invariants;
        spec.invariant_names = new_names;
    }

    if !cfg.properties.is_empty() {
        let instances = temporal_instances(spec, checker_config);
        for prop_name in &cfg.properties {
            match cfg_definition(&spec.definitions, &spec.theorem_names, prop_name.as_ref()) {
                Some((params, expr)) if params.is_empty() => {
                    let mode = match checker_config.liveness_engine {
                        LivenessEngine::Legacy => Classification::Rewriting,
                        LivenessEngine::Tableau => Classification::Syntactic,
                    };
                    let parts = crate::ast::classify_property(
                        expr,
                        &spec.vars,
                        &spec.definitions,
                        &instances,
                        mode,
                    )
                    .map_err(|e| format!("PROPERTY '{prop_name}': {e}"))?;
                    add_property_parts(spec, prop_name, parts);
                    checker_config.properties.push(prop_name.clone());
                }
                Some(_) => {
                    return Err(format!(
                        "PROPERTY definition '{}' must have zero parameters",
                        prop_name
                    ));
                }
                None => {
                    return Err(format!(
                        "PROPERTY definition '{}' not found in spec",
                        prop_name
                    ));
                }
            }
        }
        checker_config.check_liveness = true;
    }

    if let Some(ref sym_name) = cfg.symmetry
        && cli_symmetry.is_empty()
    {
        match cfg_definition(&spec.definitions, &spec.theorem_names, sym_name.as_ref()) {
            Some((params, expr)) if params.is_empty() => {
                let written = replacing_definition(sym_name, &spec.operator_overrides);
                if is_value_definition(&written) {
                    return Err(format!(
                        "SYMMETRY definition '{sym_name}' is given a value in the cfg: TLC requires it to be a definition, a set of permutations"
                    ));
                }
                let arguments = match spec.operator_arities.get(&written) {
                    Some(arguments) => *arguments,
                    None => Some(crate::parser::sany_argument_count(expr)),
                };
                checker_config.symmetry_definition =
                    Some((sym_name.clone(), (**expr).clone(), arguments));
            }
            Some(_) => {
                return Err(format!(
                    "SYMMETRY definition '{sym_name}' must have zero parameters"
                ));
            }
            None if spec.constants.contains(sym_name) => {
                checker_config.symmetric_constants.push(sym_name.clone());
            }
            None => {
                return Err(format!(
                    "SYMMETRY definition '{sym_name}' not found in spec"
                ));
            }
        }
    }

    if let Some(check_dl) = cfg.check_deadlock
        && !cli_allow_deadlock
    {
        checker_config.allow_deadlock = !check_dl;
    }

    if cfg.symbolic_integers == Some(false) {
        warnings.push(BOUNDED_INTEGERS_WARNING.to_string());
    }

    for c in &cfg.constraints {
        match cfg_definition(&spec.definitions, &spec.theorem_names, c.as_ref()) {
            Some((params, expr)) if params.is_empty() => {
                checker_config.state_constraints.push((**expr).clone());
                checker_config.state_constraint_names.push(Some(c.clone()));
            }
            Some(_) => {
                return Err(format!(
                    "CONSTRAINT definition '{}' must have zero parameters",
                    c
                ));
            }
            None => {
                return Err(format!("CONSTRAINT definition '{}' not found in spec", c));
            }
        }
    }

    for c in &cfg.action_constraints {
        match spec.definitions.get(c.as_ref()) {
            Some((params, expr)) if params.is_empty() => {
                checker_config.action_constraints.push((**expr).clone());
                checker_config.action_constraint_names.push(Some(c.clone()));
            }
            Some(_) => {
                return Err(format!(
                    "ACTION_CONSTRAINT definition '{c}' must have zero parameters"
                ));
            }
            None => {
                return Err(format!(
                    "ACTION_CONSTRAINT definition '{c}' not found in spec"
                ));
            }
        }
    }

    if let Some(view_name) = &cfg.view {
        match cfg_definition(&spec.definitions, &spec.theorem_names, view_name.as_ref()) {
            Some((params, expr)) if params.is_empty() => {
                if spec.vars.is_empty() && !is_written_value(expr) {
                    return Err(format!(
                        "the view function {view_name} cannot be a constant"
                    ));
                }
                if is_written_value(expr) {
                    warnings.push(format!(
                        "the view function {view_name} is a constant, so the search ends after one state"
                    ));
                }
                checker_config.view = Some((**expr).clone());
                checker_config.view_name = Some(view_name.clone());
            }
            Some(_) => {
                return Err(format!(
                    "VIEW definition '{view_name}' must have zero parameters"
                ));
            }
            None => {
                return Err(format!("VIEW definition '{view_name}' not found in spec"));
            }
        }
    }

    for (directive, name) in &cfg.unsupported {
        warnings.push(format!(
            "{directive} '{name}' is not yet supported, ignoring"
        ));
    }

    Ok(warnings)
}

/// Makes each constant the cfg replaces by a definition that varies in the search
/// ([`crate::eval::varies_in_search`]) stand for that definition, so that it is evaluated at
/// each use, a directive can name it and a `PROPERTY` is not read as if it had one value.
fn define_varying_constants(spec: &mut Spec, checker_config: &CheckerConfig) {
    let constants: Vec<&(Arc<str>, Arc<str>)> = spec
        .constant_substitutions
        .iter()
        .filter(|(name, _)| {
            !spec.constant_operators.contains_key(name) && !spec.definitions.contains_key(name)
        })
        .collect();
    let uses_instances = constants.iter().any(|(_, target)| {
        crate::eval::calls_instance(
            &Expr::Var(target.clone()),
            &spec.definitions,
            &spec.constant_substitutions,
        )
    });
    let varying: Vec<_> = with_instances(spec, checker_config, uses_instances, || {
        constants
            .into_iter()
            .filter(|(_, target)| {
                crate::eval::varies_in_search(
                    &Expr::Var(target.clone()),
                    &spec.definitions,
                    &spec.constant_substitutions,
                )
            })
            .map(|(name, target)| {
                let definition = crate::checker::replaced_constant(name, target);
                (name.clone(), definition)
            })
            .collect()
    });
    spec.definitions.extend(varying);
}

/// `evaluate` with the instances of `spec` those of the run, if they are `needed`. A failure
/// to load them is reported when the run loads them.
#[cfg(not(target_arch = "wasm32"))]
fn with_instances<T>(
    spec: &Spec,
    checker_config: &CheckerConfig,
    needed: bool,
    evaluate: impl FnOnce() -> T,
) -> T {
    let spec_path = checker_config.spec_path.as_ref().filter(|_| needed);
    let Some(spec_path) = spec_path else {
        return evaluate();
    };
    crate::eval::clear_resolved_instances();
    if crate::checker::load_instances(spec, &spec.definitions, spec_path, true).is_err() {
        crate::eval::clear_resolved_instances();
    }
    let result = evaluate();
    crate::eval::clear_resolved_instances();
    result
}

#[cfg(target_arch = "wasm32")]
fn with_instances<T>(_: &Spec, _: &CheckerConfig, _: bool, evaluate: impl FnOnce() -> T) -> T {
    evaluate()
}

/// Leaves out of the invariants detected by their names the definitions `used_otherwise`:
/// a `CONSTRAINT` or an `INIT`, say, is not meant to hold in every state.
pub(crate) fn leave_out_invariants(spec: &mut Spec, used_otherwise: &[Arc<str>]) {
    let (names, invariants) = std::mem::take(&mut spec.invariant_names)
        .into_iter()
        .zip(std::mem::take(&mut spec.invariants))
        .filter(|(name, _)| {
            !name
                .as_ref()
                .is_some_and(|name| used_otherwise.contains(name))
        })
        .unzip();
    spec.invariant_names = names;
    spec.invariants = invariants;
}

/// Whether a cfg directive that takes a definition without parameters can take `name`.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn names_a_definition(spec: &Spec, name: &str) -> bool {
    cfg_definition(&spec.definitions, &spec.theorem_names, name)
        .is_some_and(|(params, _)| params.is_empty())
}

/// What a cfg without an `INVARIANT` section is warned of: the invariants detected by
/// their names.
fn detected_invariants_warning(spec: &Spec) -> Option<String> {
    let detected: Vec<&str> = spec
        .invariant_names
        .iter()
        .flatten()
        .map(|n| n.as_ref())
        .collect();
    (!detected.is_empty()).then(|| {
        format!(
            "{} checked as invariant(s) because of the Inv/TypeOK/NotSolved naming convention; \
             the cfg has no INVARIANT section, and TLC would check none of them. List them \
             under INVARIANT to match TLC",
            detected.join(", ")
        )
    })
}

/// Whether `expr` is a number or a string as written: in a module without
/// variables, TLC evaluates every other definition once, as a constant, and
/// rejects the result as a view.
fn is_written_value(expr: &Expr) -> bool {
    matches!(expr, Expr::Lit(Value::Int(_) | Value::Str(_)))
}

/// The conjuncts of `body`, the definition `name` of a `SPECIFICATION` or one
/// it names, its temporal definitions inlined, that form its initial
/// predicate, each with the name TLC reports it by (`Spec::written_conjuncts`):
/// one written as the name of a definition with a temporal operator stands for
/// that definition's conjuncts, as TLC reads a `SPECIFICATION`. Where the
/// written conjuncts are not known, as for the operator of an instance, those that are
/// a name or a literal once inlined have it. `replaced` are the conjuncts read so far whose
/// name the cfg replaces: one of them again adds nothing to the conjunction, and names the
/// cfg replaces by one another would never end.
fn named_init_conjuncts(
    name: &Arc<str>,
    body: &Expr,
    spec: &Spec,
    replaced: &RefCell<Vec<(Arc<str>, Expr)>>,
) -> Vec<(Option<Arc<str>>, Expr)> {
    let known = spec
        .written_conjuncts
        .get(name)
        .and_then(|conjuncts| init_conjuncts_as_written(conjuncts, body, spec, replaced));
    known.unwrap_or_else(|| inlined_init_conjuncts(body, spec, replaced))
}

/// [`named_init_conjuncts`] of a `body` whose written conjuncts are not known.
fn inlined_init_conjuncts(
    body: &Expr,
    spec: &Spec,
    replaced: &RefCell<Vec<(Arc<str>, Expr)>>,
) -> Vec<(Option<Arc<str>>, Expr)> {
    crate::ast::specification_conjuncts(body, &spec.definitions)
        .init
        .iter()
        .flat_map(crate::checker::init_conjuncts)
        .flat_map(|(name, conjunct)| match name {
            Some(name) => conjuncts_named(&name, conjunct, spec, replaced),
            None => vec![(None, conjunct.clone())],
        })
        .collect()
}

/// [`named_init_conjuncts`] of a `body` whose conjuncts are written as `conjuncts`, or
/// `None` when it does not have them or they are not known.
fn init_conjuncts_as_written(
    conjuncts: &[WrittenConjunct],
    body: &Expr,
    spec: &Spec,
    replaced: &RefCell<Vec<(Arc<str>, Expr)>>,
) -> Option<Vec<(Option<Arc<str>>, Expr)>> {
    if conjuncts.is_empty() {
        return None;
    }
    let leaves = conjunction_leaves(body, conjuncts.len())?;
    let of_each = conjuncts
        .iter()
        .zip(leaves)
        .flat_map(|(conjunct, leaf)| match conjunct {
            WrittenConjunct::Name(name) => conjuncts_named(name, leaf, spec, replaced),
            WrittenConjunct::Conjunction(inner) => {
                init_conjuncts_as_written(inner, leaf, spec, replaced)
                    .unwrap_or_else(|| inlined_init_conjuncts(leaf, spec, replaced))
            }
            WrittenConjunct::Other => {
                let init = crate::ast::specification_conjuncts(leaf, &spec.definitions).init;
                init.into_iter().map(|init| (None, init)).collect()
            }
        })
        .collect();
    Some(of_each)
}

/// [`named_init_conjuncts`] of the conjunct `leaf` written as `name`. Where the cfg
/// replaces `name` by a definition, TLC reads what that one is written as: a name, `TRUE`
/// or `FALSE` is reported by it, a conjunction has conjuncts of its own, and any other
/// expression is evaluated in the search, as is all of a definition that reads a variable.
/// A value the cfg gives is reported by `name`.
fn conjuncts_named(
    name: &Arc<str>,
    leaf: &Expr,
    spec: &Spec,
    replaced: &RefCell<Vec<(Arc<str>, Expr)>>,
) -> Vec<(Option<Arc<str>>, Expr)> {
    let replacement = definition_replacing(name, leaf, spec);
    if replacement.is_some() {
        let conjunct = (name.clone(), leaf.clone());
        if replaced.borrow().contains(&conjunct) {
            return Vec::new();
        }
        replaced.borrow_mut().push(conjunct);
    }
    if crate::ast::has_temporal_operator(leaf) {
        return named_init_conjuncts(replacement.unwrap_or(name), leaf, spec, replaced);
    }
    let Some(replacement) = replacement else {
        return vec![(Some(name.clone()), leaf.clone())];
    };
    let names_variable =
        |part: &Expr| matches!(part, Expr::Var(variable) if spec.vars.contains(variable));
    if crate::eval::refers_through_definitions(leaf, &spec.definitions, &names_variable) {
        return vec![(None, leaf.clone())];
    }
    let definition = spec.definitions.get(replacement).map(|(_, body)| body);
    match (spec.written_conjuncts.get(replacement), definition) {
        (Some(conjuncts), Some(definition)) => {
            let body = match leaf {
                Expr::Var(_) => definition,
                inlined => inlined,
            };
            init_conjuncts_as_written(conjuncts, body, spec, replaced)
                .unwrap_or_else(|| vec![(None, leaf.clone())])
        }
        (None, Some(definition)) if matches!(definition.as_ref(), Expr::Lit(_)) => {
            vec![(Some(name.clone()), leaf.clone())]
        }
        _ => vec![(None, leaf.clone())],
    }
}

/// The definition the cfg replaces `name` by where it is written for `leaf`. A
/// replacement that is only for a module the spec extends (`name <- [M] Def`) has left
/// the definition of `name` as it was, so it applies where `leaf` is not that one.
fn definition_replacing<'a>(name: &Arc<str>, leaf: &Expr, spec: &'a Spec) -> Option<&'a Arc<str>> {
    let constant = spec
        .constant_substitutions
        .iter()
        .find(|(replaced, _)| replaced == name)
        .map(|(_, definition)| definition);
    constant.or_else(|| {
        let replaced = spec.operator_overrides.get(name)?;
        let is_unchanged = spec
            .definitions
            .get(name)
            .is_some_and(|(_, body)| body.as_ref() == leaf);
        replaced
            .iter()
            .find(|replaced| replaced.names_for_root)
            .or_else(|| replaced.first().filter(|_| !is_unchanged))
            .map(|replaced| &replaced.target)
    })
}

/// The `count` conjuncts of `body` as the parser joins written conjuncts, each
/// to the conjunction of those before it; `None` when `body` has fewer.
fn conjunction_leaves(body: &Expr, count: usize) -> Option<Vec<&Expr>> {
    let mut leaves = Vec::with_capacity(count);
    let mut rest = body;
    for _ in 1..count {
        let Expr::And(earlier, last) = rest else {
            return None;
        };
        leaves.push(last.as_ref());
        rest = earlier;
    }
    leaves.push(rest);
    leaves.reverse();
    Some(leaves)
}

/// Route a classified `PROPERTY` into the checks that run it. Its `[]P` conjuncts
/// become one invariant, so the property is reported (and counted) once.
fn add_property_parts(spec: &mut Spec, name: &Arc<str>, parts: Vec<PropertyPart>) {
    let mut invariant: Option<Expr> = None;
    for part in parts {
        match part {
            PropertyPart::Init(predicate) => spec.safety_properties.push(SafetyProperty::Init {
                name: name.clone(),
                predicate,
            }),
            PropertyPart::Invariant(predicate) => {
                invariant = Some(match invariant {
                    Some(earlier) => Expr::And(Box::new(earlier), Box::new(predicate)),
                    None => predicate,
                });
            }
            PropertyPart::Action(formula) => spec.safety_properties.push(SafetyProperty::Action {
                name: name.clone(),
                formula,
            }),
            PropertyPart::Liveness(formula) => spec.liveness_properties.push(LivenessProperty {
                name: name.clone(),
                formula,
                from_specification: false,
            }),
        }
    }
    if let Some(predicate) = invariant {
        spec.invariants.push(predicate);
        spec.invariant_names.push(Some(name.clone()));
    }
}

/// Whether an assumption is more than fairness the constants select, which the
/// legacy engine applies as it applies the fairness written as a conjunct.
fn has_unapplied_assumptions(spec: &Spec) -> bool {
    !spec
        .temporal_assumptions
        .iter()
        .all(|formula| crate::ast::becomes_fairness(formula, &spec.vars, &spec.definitions))
}

/// The warning that the legacy engine leaves out the temporal assumptions of the
/// specification `source` names, `None` when it has none.
fn unapplied_assumptions_warning(spec: &Spec, source: &str) -> Option<String> {
    has_unapplied_assumptions(spec).then(|| {
        format!(
            "{source}: its temporal conjuncts other than WF/SF are assumptions (as in TLC), \
             not properties to check; the legacy liveness engine does not restrict the behaviors \
             checked by them, so a reported liveness violation may be one they exclude; the \
             tableau engine applies them (--liveness-engine tableau)"
        )
    })
}

/// Temporal conjuncts of a `*Spec` definition are checked as properties only in the
/// legacy mode without a cfg that defines the behavior; TLC treats them as
/// assumptions. Returns the deprecation warning when that mode is in effect.
pub fn legacy_temporal_warning(spec: &Spec, check_liveness: bool) -> Option<String> {
    let mut names: Vec<&str> = spec
        .liveness_properties
        .iter()
        .filter(|p| p.from_specification)
        .map(|p| p.name.as_ref())
        .collect();
    names.dedup();
    if !check_liveness || names.is_empty() {
        return None;
    }
    let unapplied = if !has_unapplied_assumptions(spec) {
        ""
    } else {
        ". A conjunct that holds a fairness condition, such as WF_v(A) \\/ WF_v(B), is an \
         assumption, which the legacy liveness engine does not apply"
    };
    Some(format!(
        "temporal formulas in {} are checked as properties because no cfg SPECIFICATION \
         is given; this is deprecated: TLC treats a specification's temporal conjuncts as \
         assumptions. Use a cfg with SPECIFICATION <name> and list the properties to check \
         under PROPERTY{unapplied}",
        names.join(", ")
    ))
}

/// The definition a cfg directive names. As in TLC, a name defined by a named
/// `ASSUME` or `THEOREM` cannot be named from the cfg.
fn cfg_definition<'a>(
    definitions: &'a crate::ast::DefinitionMap,
    theorem_names: &BTreeSet<Arc<str>>,
    name: &str,
) -> Option<&'a (Vec<Arc<str>>, Arc<Expr>)> {
    definitions
        .get(name)
        .filter(|_| !theorem_names.contains(name))
}

/// The definition that stands for `name` under the cfg's `name <- Def` or
/// `name = value` substitution: `name` itself when none replaces it.
fn replacing_definition(name: &Arc<str>, overrides: &crate::parser::OperatorOverrides) -> Arc<str> {
    overrides
        .get(name)
        .and_then(|replacements| replacements.iter().find(|replaced| replaced.names_for_root))
        .map_or_else(|| name.clone(), |replaced| replaced.target.clone())
}

/// The body `expr` stands for when it only names another zero-parameter
/// definition, as the definition of an operator a cfg substitution replaces does,
/// followed until it names none.
fn referenced_definition(expr: &Arc<Expr>, definitions: &crate::ast::DefinitionMap) -> Arc<Expr> {
    let mut body = expr.clone();
    for _ in 0..definitions.len() {
        match body.as_ref() {
            Expr::Var(name) => match definitions.get(name) {
                Some((params, referenced)) if params.is_empty() => body = referenced.clone(),
                _ => break,
            },
            _ => break,
        }
    }
    body
}

/// The definition whose body [`referenced_definition`] finds for the definition `name`.
fn referenced_name(name: &Arc<str>, definitions: &crate::ast::DefinitionMap) -> Arc<str> {
    let mut referenced = name;
    for _ in 0..definitions.len() {
        let body = definitions.get(referenced).map(|(_, body)| body.as_ref());
        match body {
            Some(Expr::Var(next))
                if definitions
                    .get(next)
                    .is_some_and(|(params, _)| params.is_empty()) =>
            {
                referenced = next
            }
            _ => break,
        }
    }
    referenced.clone()
}

/// The instances of `spec` when `expr` calls an operator of one, and none otherwise.
fn instances_used_by(
    expr: &Expr,
    spec: &Spec,
    checker_config: &CheckerConfig,
) -> InstanceDefinitions {
    if crate::eval::refers_through_definitions(expr, &spec.definitions, &|e| {
        matches!(e, Expr::QualifiedCall(..))
    }) {
        temporal_instances(spec, checker_config)
    } else {
        InstanceDefinitions::default()
    }
}

/// The temporal conjuncts of a definition whose name ends in `Spec`, each in the one
/// place a run in which no cfg defines the behavior gives it.
#[derive(Default)]
struct ModuleSpecification {
    fairness: Vec<crate::ast::FairnessConstraint>,
    quantified_fairness: Vec<(Arc<str>, Expr, Expr)>,
    /// The conjuncts that hold a fairness condition without being one, such as
    /// `WF_v(A) \/ WF_v(B)`: they restrict the behaviors as fairness does.
    assumptions: Vec<Expr>,
    /// Every other conjunct, a property to check.
    properties: Vec<Expr>,
    /// Why an operator of its body could not be expanded.
    error: Option<String>,
    /// Whether its body holds a temporal operator, `[][Next]_v` included.
    is_temporal: bool,
}

impl ModuleSpecification {
    fn read(body: &Expr, spec: &Spec, checker_config: &CheckerConfig) -> Self {
        let instances = instances_used_by(body, spec, checker_config);
        let (inlined, error) = match crate::ast::inline_temporal_definitions(
            body,
            &spec.vars,
            &spec.definitions,
            &instances,
        ) {
            Ok(inlined) => (inlined, None),
            Err(error) => (body.clone(), Some(error)),
        };
        let mut specification = ModuleSpecification {
            is_temporal: error.is_some() || crate::ast::has_temporal_operator(&inlined),
            error,
            ..Default::default()
        };
        for conjunct in crate::ast::temporal_conjuncts(&inlined) {
            if crate::ast::holds_fairness(&conjunct, &spec.definitions)
                && !crate::ast::is_fairness(&conjunct)
            {
                specification.assumptions.push(conjunct);
            } else {
                crate::ast::collect_temporal(
                    &conjunct,
                    &mut specification.fairness,
                    &mut specification.properties,
                    &mut specification.quantified_fairness,
                    &mut Vec::new(),
                );
            }
        }
        specification
    }

    /// Whether every temporal conjunct is also one of `other`, which then leaves
    /// nothing of this definition out.
    fn is_within(&self, other: &Self) -> bool {
        fn all_in<T: PartialEq>(items: &[T], others: &[T]) -> bool {
            items.iter().all(|item| others.contains(item))
        }
        self.error.is_none()
            && all_in(&self.fairness, &other.fairness)
            && all_in(&self.quantified_fairness, &other.quantified_fairness)
            && all_in(&self.assumptions, &other.assumptions)
            && all_in(&self.properties, &other.properties)
    }
}

/// Whether `body` is nothing but an operator of an instance, also through the names of
/// other definitions: a formula of another module, about its mapped variables.
fn is_instance_operator(body: &Expr, definitions: &crate::ast::DefinitionMap) -> bool {
    let mut body = body;
    for _ in 0..=definitions.len() {
        match body {
            Expr::QualifiedCall(..) => return true,
            Expr::Var(name) | Expr::FnCall(name, _) => match definitions.get(name) {
                Some((_, named)) => body = named,
                None => return false,
            },
            _ => return false,
        }
    }
    false
}

/// The temporal conjuncts of the definition that is the behavior of a run in which no
/// cfg defines it. A run has one behavior, so they come from one definition: `Spec`, or
/// else the only definition whose name ends in `Spec` and whose temporal formula the
/// module states itself, not one that only names an operator of an instance. Several
/// that state the same temporal conjuncts count as one; with several that differ none
/// is applied. Its fairness is assumed and its other temporal conjuncts are checked as
/// properties. Called once the modules are merged and the cfg, if any, is applied, since
/// the operators the conjuncts name may be those of another module. Only a run that
/// checks liveness needs it; a second call does nothing. Returns the warnings: an
/// operator that cannot be expanded, and the definitions left out.
pub fn read_module_specifications(spec: &mut Spec, checker_config: &CheckerConfig) -> Vec<String> {
    read_module_behavior(spec, checker_config, &[])
}

/// [`read_module_specifications`] with the definitions the cfg lists under `PROPERTY`.
/// None of them is the behavior, not even `Spec`: a formula that is checked is not
/// assumed.
fn read_module_behavior(
    spec: &mut Spec,
    checker_config: &CheckerConfig,
    properties: &[Arc<str>],
) -> Vec<String> {
    if spec.specification_names.is_empty() {
        return Vec::new();
    }
    let mut candidates = Vec::new();
    let mut left_out = Vec::new();
    for name in std::mem::take(&mut spec.specification_names) {
        let Some((_, body)) = spec.definitions.get(&name) else {
            continue;
        };
        if properties.contains(&name) {
            continue;
        }
        let read = ModuleSpecification::read(body, spec, checker_config);
        let is_named_spec = name.as_ref() == "Spec";
        if is_named_spec || (read.is_temporal && !is_instance_operator(body, &spec.definitions)) {
            candidates.push((name, read));
        } else if read.is_temporal {
            left_out.push((name, read));
        }
    }
    let has_candidates = !candidates.is_empty();
    let chosen = candidates
        .iter()
        .position(|(name, _)| name.as_ref() == "Spec")
        .or_else(|| {
            let (_, first) = candidates.first()?;
            candidates
                .iter()
                .skip(1)
                .all(|(_, other)| first.is_within(other) && other.is_within(first))
                .then_some(0)
        })
        .map(|index| candidates.remove(index));
    let (chosen_name, behavior) = chosen.unzip();
    let behavior: ModuleSpecification = behavior.unwrap_or_default();
    left_out.extend(candidates);

    let mut warnings = Vec::new();
    if let (Some(name), Some(error)) = (&chosen_name, &behavior.error) {
        warnings.push(format!(
            "the temporal formulas {name} names through other definitions are not applied \
             or checked: {error}"
        ));
    }
    let left_out: Vec<&str> = left_out
        .iter()
        .filter(|(_, read)| !read.is_within(&behavior))
        .map(|(name, _)| name.as_ref())
        .collect();
    if !left_out.is_empty() {
        let reason = match &chosen_name {
            Some(name) => format!("{name} defines the behavior"),
            None if has_candidates => "the module has several definitions that could be its \
                                       behavior, and none is named Spec"
                .to_string(),
            None => "a definition that only names an operator of an instance is not taken as \
                     the behavior"
                .to_string(),
        };
        warnings.push(format!(
            "the fairness and temporal formulas of {} are neither assumed nor checked: \
             {reason}. Choose the behavior with SPECIFICATION <name> in a cfg",
            left_out.join(", ")
        ));
    }

    spec.fairness = behavior.fairness;
    spec.quantified_fairness = behavior.quantified_fairness;
    spec.temporal_assumptions = behavior.assumptions;
    spec.liveness_properties = chosen_name
        .iter()
        .flat_map(|name| {
            behavior.properties.iter().map(|formula| LivenessProperty {
                name: name.clone(),
                formula: formula.clone(),
                from_specification: true,
            })
        })
        .collect();
    warnings
}

fn resolve_specification(
    spec_name: &Arc<str>,
    spec: &mut Spec,
    checks_liveness: bool,
    checker_config: &CheckerConfig,
) -> Result<Vec<String>, String> {
    let (expr_clone, written_name) =
        match cfg_definition(&spec.definitions, &spec.theorem_names, spec_name.as_ref()) {
            Some((params, expr)) if params.is_empty() => (
                referenced_definition(expr, &spec.definitions),
                referenced_name(spec_name, &spec.definitions),
            ),
            Some(_) => {
                return Err(format!(
                    "SPECIFICATION definition '{}' must have zero parameters",
                    spec_name
                ));
            }
            None => {
                return Err(format!(
                    "SPECIFICATION definition '{}' not found in spec",
                    spec_name
                ));
            }
        };
    let expr_clone = crate::ast::without_conjunct_labels(&expr_clone);
    let instances = instances_used_by(&expr_clone, spec, checker_config);
    let inlined = crate::ast::inline_temporal_definitions(
        &expr_clone,
        &spec.vars,
        &spec.definitions,
        &instances,
    )
    .map_err(|e| format!("SPECIFICATION '{spec_name}': {e}"))?;
    let conjuncts = crate::ast::specification_conjuncts(&inlined, &spec.definitions);
    let mut next_relations = conjuncts.next;
    if next_relations.len() > 1 {
        return Err(format!(
            "SPECIFICATION '{spec_name}' has {} conjuncts of the form [][Next]_v; as in \
             TLC, a specification must have exactly one next-state relation",
            next_relations.len()
        ));
    }
    if let Some(next_expr) = next_relations.pop() {
        spec.init = match conjuncts.init {
            init if spec.vars.is_empty() => init,
            Some(Expr::Lit(Value::Bool(_))) | None => None,
            init => init,
        };
        spec.specification_init = Some(named_init_conjuncts(
            &written_name,
            &inlined,
            spec,
            &RefCell::default(),
        ));
        spec.next = Some(next_expr);
        spec.fairness = conjuncts.fairness;
        spec.quantified_fairness = conjuncts.quantified_fairness;
        spec.temporal_assumptions = conjuncts.assumptions;
        if checker_config.liveness_engine == LivenessEngine::Tableau {
            return Ok(Vec::new());
        }
        let instance_fairness = spec.temporal_assumptions.iter().any(|assumption| {
            crate::eval::refers_through_definitions(assumption, &spec.definitions, &|e| {
                matches!(e, Expr::InstanceEnabled(..))
            })
        });
        if checks_liveness && instance_fairness {
            return Err(format!(
                "SPECIFICATION '{spec_name}': its fairness is written in an instance that maps \
                 variables to expressions, so it is evaluated over the instance's own \
                 variables, which the legacy liveness engine does not support; use \
                 --liveness-engine tableau"
            ));
        }
        if !checks_liveness {
            return Ok(Vec::new());
        }
        let source = format!("SPECIFICATION '{spec_name}'");
        return Ok(unapplied_assumptions_warning(spec, &source)
            .into_iter()
            .collect());
    }
    Err(format!(
        "SPECIFICATION '{}': expected Init /\\ [][Next]_vars form",
        spec_name
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn override_error(module: &str, cfg: &str) -> String {
        let spec = crate::parser::parse(module).unwrap();
        let cfg = parse_cfg(cfg).unwrap();
        match override_operators(&cfg, spec, module, None, &[]) {
            Ok(_) => panic!("the substitution should be rejected"),
            Err(error) => error,
        }
    }

    #[test]
    fn a_value_for_the_view_is_rejected() {
        let module = "---- MODULE M ----\nVARIABLE x\nView == x\n====\n";
        let error = override_error(module, "VIEW View\nCONSTANT View = 1\n");
        assert!(
            error.contains("the view function View cannot be a constant"),
            "{error}"
        );
    }

    #[test]
    fn a_command_line_value_for_a_definition_wins_over_the_cfg() {
        let module = "---- MODULE M ----\nK == 3\n====\n";
        let spec = crate::parser::parse(module).unwrap();
        let cfg = parse_cfg("CONSTANT K = 1\n").unwrap();
        let cli = [(Arc::from("K"), Value::Int(4))];
        let overridden = override_operators(&cfg, spec, module, None, &cli).unwrap();
        let value = overridden
            .definitions
            .get("K")
            .map(|(_, body)| body.as_ref());
        assert!(matches!(value, Some(Expr::Lit(Value::Int(4)))), "{value:?}");
    }

    #[test]
    fn operator_substitution_needs_the_same_arity() {
        let module = "---- MODULE M ----\nEXTENDS Naturals\nBump(n) == n + 1\nTwo == 2\n====\n";
        let error = override_error(module, "CONSTANT Bump <- Two\n");
        assert!(
            error.contains("'Two' must take as many arguments as 'Bump' (1), not 0"),
            "{error}"
        );
    }

    #[test]
    fn operator_substitution_needs_a_known_operator() {
        let module = "---- MODULE M ----\nEXTENDS Naturals\nTwo == 2\n====\n";
        let error = override_error(module, "CONSTANT Natural <- Two\n");
        assert!(
            error.contains(
                "'Natural' is neither a CONSTANT nor an operator that can be substituted"
            ),
            "{error}"
        );
    }

    #[test]
    fn operator_substitution_replaces_uses_and_the_definition() {
        let module = "---- MODULE M ----\nEXTENDS Naturals\nBump(n) == n + 1\n\
                      MCBump(n) == n + 2\nUse == Bump(1)\n====\n";
        let spec = crate::parser::parse(module).unwrap();
        let cfg = parse_cfg("CONSTANT Bump <- MCBump\n").unwrap();
        let Ok(spec) = override_operators(&cfg, spec, module, None, &[]) else {
            panic!("the substitution should apply");
        };
        let body = |name: &str| spec.definitions.get(name).map(|(_, body)| (**body).clone());
        assert_eq!(
            body("Bump"),
            Some(Expr::FnCall("MCBump".into(), vec![Expr::Var("n".into())]))
        );
        assert_eq!(
            body("Use"),
            Some(Expr::FnCall(
                "MCBump".into(),
                vec![Expr::Lit(Value::Int(1))]
            ))
        );
    }

    #[test]
    fn parse_init_next() {
        let input = "INIT Init\nNEXT Next";
        let cfg = parse_cfg(input).unwrap();
        assert_eq!(cfg.init.as_deref(), Some("Init"));
        assert_eq!(cfg.next.as_deref(), Some("Next"));
    }

    #[test]
    fn parse_specification() {
        let input = "SPECIFICATION Spec";
        let cfg = parse_cfg(input).unwrap();
        assert_eq!(cfg.specification.as_deref(), Some("Spec"));
    }

    #[test]
    fn parse_specification_with_init_next_errors() {
        let input = "SPECIFICATION Spec\nINIT Init";
        let result = parse_cfg(input);
        assert!(result.is_err());
        assert!(result.unwrap_err().contains("mutually exclusive"));
    }

    #[test]
    fn parse_constants() {
        let input = "CONSTANT\nRM = {rm1, rm2, rm3}\nN = 5\nFlag = TRUE";
        let cfg = parse_cfg(input).unwrap();
        assert_eq!(cfg.constants.len(), 3);
        assert_eq!(cfg.constants[0].0.as_ref(), "RM");
        let mut expected_set = BTreeSet::new();
        expected_set.insert(Value::Model("rm1".into()));
        expected_set.insert(Value::Model("rm2".into()));
        expected_set.insert(Value::Model("rm3".into()));
        assert_eq!(cfg.constants[0].1, Value::set(expected_set));
        assert_eq!(cfg.constants[1].1, Value::Int(5));
        assert_eq!(cfg.constants[2].1, Value::Bool(true));
    }

    #[test]
    fn parse_constant_substitutions() {
        let input = "CONSTANTS\n    Owners <- TraceOwners\n    N = 2\n    Work <- TraceWork";
        let cfg = parse_cfg(input).unwrap();
        let names = |pairs: &[(Arc<str>, Arc<str>)]| -> Vec<(String, String)> {
            pairs
                .iter()
                .map(|(n, t)| (n.to_string(), t.to_string()))
                .collect()
        };
        assert_eq!(
            names(&cfg.substitutions),
            [
                ("Owners".to_string(), "TraceOwners".to_string()),
                ("Work".to_string(), "TraceWork".to_string())
            ]
        );
        assert_eq!(cfg.constants, [(Arc::from("N"), Value::Int(2))]);
    }

    #[test]
    fn parse_module_scoped_directives() {
        let input = "CONSTANTS\n  Limit <- [Other] Def\n  Ballot <-[Voting]MCBallot\n  \
                     NoVal = [Base]nv\n  Rec = [f |-> 1]\n  Top = [Base] 2";
        let cfg = parse_cfg(input).unwrap();
        let scoped = |name: &str, module: &str, target: &str| ModuleScoped {
            name: Arc::from(name),
            module: Arc::from(module),
            replacement: Arc::from(target),
        };
        assert_eq!(
            cfg.module_substitutions,
            [
                scoped("Limit", "Other", "Def"),
                scoped("Ballot", "Voting", "MCBallot")
            ]
        );
        assert!(cfg.substitutions.is_empty());
        assert_eq!(
            cfg.module_constants,
            [
                ModuleScoped {
                    name: Arc::from("NoVal"),
                    module: Arc::from("Base"),
                    replacement: Value::Model(Arc::from("nv")),
                },
                ModuleScoped {
                    name: Arc::from("Top"),
                    module: Arc::from("Base"),
                    replacement: Value::Int(2),
                }
            ]
        );
        assert_eq!(cfg.constants.len(), 1);
        assert_eq!(cfg.constants[0].0.as_ref(), "Rec");
    }

    #[test]
    fn substituted_constant_takes_the_definition_value() {
        let mut spec = crate::parser::parse(
            "---- MODULE Subst ----\nEXTENDS Integers\nCONSTANT Limit\nVARIABLE x\n\
             TraceLimit == 1 + 2\nInit == x = 0\nNext == x < Limit /\\ x' = x + 1\n====",
        )
        .unwrap();
        let cfg = parse_cfg("CONSTANT Limit <- TraceLimit\nINIT Init\nNEXT Next").unwrap();
        let mut domains = Env::new();
        let mut checker_config = CheckerConfig::default();
        apply_config(
            &cfg,
            &mut spec,
            &mut domains,
            &mut checker_config,
            &[],
            &[],
            false,
        )
        .unwrap();
        let (domains, _) = crate::checker::prepare_spec(&spec, &domains, true, None, true).unwrap();
        assert_eq!(domains.get(&Arc::from("Limit")), Some(&Value::Int(3)));
    }

    fn substituted_constants(module: &str, cfg: &str, caller: &[(&str, Value)]) -> Env {
        let mut spec = crate::parser::parse(module).unwrap();
        let cfg = parse_cfg(cfg).unwrap();
        let mut domains = Env::new();
        let mut checker_config = CheckerConfig::default();
        apply_config(
            &cfg,
            &mut spec,
            &mut domains,
            &mut checker_config,
            &[],
            &[],
            false,
        )
        .unwrap();
        for (name, value) in caller {
            domains.insert(Arc::from(*name), value.clone());
        }
        crate::checker::prepare_spec(&spec, &domains, true, None, true)
            .unwrap()
            .0
    }

    const SUBSTITUTED: &str = "---- MODULE Subst ----\nEXTENDS Integers\nCONSTANTS A, B\n\
        VARIABLE x\nDefA == B + 1\nDefB == 2\nInit == x = 0\nNext == x < A /\\ x' = x + 1\n====";

    #[test]
    fn substitution_may_use_a_constant_substituted_after_it() {
        let domains = substituted_constants(SUBSTITUTED, "CONSTANTS A <- DefA B <- DefB", &[]);
        assert_eq!(domains.get(&Arc::from("A")), Some(&Value::Int(3)));
    }

    #[test]
    fn constant_set_after_the_cfg_overrides_its_substitution() {
        let domains = substituted_constants(
            SUBSTITUTED,
            "CONSTANTS A <- DefA B <- DefB",
            &[("A", Value::Int(7))],
        );
        assert_eq!(domains.get(&Arc::from("A")), Some(&Value::Int(7)));
        assert_eq!(domains.get(&Arc::from("B")), Some(&Value::Int(2)));
    }

    #[test]
    fn parse_constant_string_values() {
        let input = "CONSTANT\nName = \"hello\"";
        let cfg = parse_cfg(input).unwrap();
        assert_eq!(cfg.constants[0].1, Value::Str("hello".into()));
    }

    #[test]
    fn parse_constant_empty_set() {
        let input = "CONSTANT\nS = {}";
        let cfg = parse_cfg(input).unwrap();
        assert_eq!(cfg.constants[0].1, Value::set(BTreeSet::new()));
    }

    #[test]
    fn parse_constant_model_value() {
        let input = "CONSTANT\nX = ModelVal";
        let cfg = parse_cfg(input).unwrap();
        assert_eq!(cfg.constants[0].1, Value::Model("ModelVal".into()));
    }

    #[test]
    fn parse_invariants() {
        let input = "INVARIANT TypeOK\nInvSafety";
        let cfg = parse_cfg(input).unwrap();
        assert_eq!(cfg.invariants.len(), 2);
        assert_eq!(cfg.invariants[0].as_ref(), "TypeOK");
        assert_eq!(cfg.invariants[1].as_ref(), "InvSafety");
    }

    #[test]
    fn parse_invariants_keyword() {
        let input = "INVARIANTS\nTypeOK\nInvSafety";
        let cfg = parse_cfg(input).unwrap();
        assert_eq!(cfg.invariants.len(), 2);
    }

    #[test]
    fn parse_properties() {
        let input = "PROPERTY Liveness";
        let cfg = parse_cfg(input).unwrap();
        assert_eq!(cfg.properties.len(), 1);
        assert_eq!(cfg.properties[0].as_ref(), "Liveness");
    }

    #[test]
    fn parse_view_ends_the_preceding_list() {
        let cfg = parse_cfg(
            "INVARIANT Small\nVIEW Project\nALIAS Show\n_RL_REWARD Tick\nPOSTCONDITION Done",
        )
        .unwrap();
        assert_eq!(cfg.invariants, [Arc::from("Small")]);
        assert_eq!(cfg.view.as_deref(), Some("Project"));
        let unsupported: Vec<(&str, &str)> = cfg
            .unsupported
            .iter()
            .map(|(directive, name)| (directive.as_str(), name.as_ref()))
            .collect();
        assert_eq!(unsupported, [("ALIAS", "Show"), ("_RL_REWARD", "Tick")]);
        assert_eq!(cfg.postconditions, [Arc::from("Done")]);
    }

    #[test]
    fn postconditions_accumulate_in_order() {
        let cfg = parse_cfg("POSTCONDITION A B\nNEXT Next\nPOSTCONDITIONS C").unwrap();
        assert_eq!(cfg.postconditions, ["A", "B", "C"].map(Arc::<str>::from));
    }

    #[test]
    fn parse_symmetry() {
        let input = "SYMMETRY Perms";
        let cfg = parse_cfg(input).unwrap();
        assert_eq!(cfg.symmetry.as_deref(), Some("Perms"));
    }

    #[test]
    fn parse_check_deadlock_true() {
        let input = "CHECK_DEADLOCK TRUE";
        let cfg = parse_cfg(input).unwrap();
        assert_eq!(cfg.check_deadlock, Some(true));
    }

    #[test]
    fn parse_check_deadlock_false() {
        let input = "CHECK_DEADLOCK FALSE";
        let cfg = parse_cfg(input).unwrap();
        assert_eq!(cfg.check_deadlock, Some(false));
    }

    #[test]
    fn parse_symbolic_integers_true() {
        let cfg = parse_cfg("SYMBOLIC_INTEGERS TRUE").unwrap();
        assert_eq!(cfg.symbolic_integers, Some(true));
    }

    #[test]
    fn parse_symbolic_integers_false() {
        let cfg = parse_cfg("SYMBOLIC_INTEGERS FALSE").unwrap();
        assert_eq!(cfg.symbolic_integers, Some(false));
    }

    #[test]
    fn error_invalid_symbolic_integers() {
        assert!(parse_cfg("SYMBOLIC_INTEGERS MAYBE").is_err());
    }

    #[test]
    fn parse_constraints() {
        let input = "CONSTRAINT BoundedState";
        let cfg = parse_cfg(input).unwrap();
        assert_eq!(cfg.constraints.len(), 1);
        assert_eq!(cfg.constraints[0].as_ref(), "BoundedState");
    }

    #[test]
    fn parse_action_constraints() {
        let input = "ACTION_CONSTRAINT FairAction";
        let cfg = parse_cfg(input).unwrap();
        assert_eq!(cfg.action_constraints.len(), 1);
        assert_eq!(cfg.action_constraints[0].as_ref(), "FairAction");
    }

    #[test]
    fn parse_line_comment() {
        let input = "\\* this is a comment\nINIT Init\n\\* another comment\nNEXT Next";
        let cfg = parse_cfg(input).unwrap();
        assert_eq!(cfg.init.as_deref(), Some("Init"));
        assert_eq!(cfg.next.as_deref(), Some("Next"));
    }

    #[test]
    fn parse_block_comment() {
        let input = "(* block comment *)\nINIT Init\nNEXT Next";
        let cfg = parse_cfg(input).unwrap();
        assert_eq!(cfg.init.as_deref(), Some("Init"));
        assert_eq!(cfg.next.as_deref(), Some("Next"));
    }

    #[test]
    fn parse_full_cfg() {
        let input = r#"
            \* TwoPhase model configuration
            CONSTANT
                RM = {rm1, rm2, rm3}
            INIT TPInit
            NEXT TPNext
            INVARIANT TPTypeOK
            CHECK_DEADLOCK TRUE
        "#;
        let cfg = parse_cfg(input).unwrap();
        assert_eq!(cfg.init.as_deref(), Some("TPInit"));
        assert_eq!(cfg.next.as_deref(), Some("TPNext"));
        assert_eq!(cfg.invariants.len(), 1);
        assert_eq!(cfg.invariants[0].as_ref(), "TPTypeOK");
        assert_eq!(cfg.check_deadlock, Some(true));
        assert_eq!(cfg.constants.len(), 1);
    }

    #[test]
    fn parse_negative_integer() {
        let input = "CONSTANT\nN = -3";
        let cfg = parse_cfg(input).unwrap();
        assert_eq!(cfg.constants[0].1, Value::Int(-3));
    }

    #[test]
    fn error_invalid_check_deadlock() {
        let input = "CHECK_DEADLOCK MAYBE";
        let result = parse_cfg(input);
        assert!(result.is_err());
    }

    #[test]
    fn error_unexpected_token() {
        let input = "= = =";
        let result = parse_cfg(input);
        assert!(result.is_err());
    }

    #[test]
    fn parse_constant_value_integers() {
        assert_eq!(parse_constant_value("42"), Some(Value::Int(42)));
        assert_eq!(parse_constant_value("-5"), Some(Value::Int(-5)));
        assert_eq!(parse_constant_value("0"), Some(Value::Int(0)));
    }

    #[test]
    fn a_word_that_starts_with_a_digit_is_one_value() {
        let model = |name: &str| Value::Model(Arc::from(name));
        assert_eq!(parse_constant_value("1a"), Some(model("1a")));
        assert_eq!(parse_constant_value("1_0a"), Some(model("1_0a")));
        for no_name in ["10_000", "1_", "_1", "__"] {
            assert_eq!(parse_constant_value(no_name), None, "{no_name}");
        }
        assert_eq!(
            parse_constant_value("{2, 1e5}"),
            Some(Value::set([Value::Int(2), model("1e5")].into()))
        );
        assert_eq!(parse_constant_value("007"), Some(Value::Int(7)));
        assert_eq!(parse_constant_value("-1a"), None);
    }

    #[test]
    fn a_name_left_over_after_a_value_is_an_error() {
        for cfg in [
            "CONSTANT c = a b",
            "CONSTANT c = 1 a",
            "CONSTANT c",
            "CONSTANTS c d = 1",
        ] {
            let error = parse_cfg(cfg).err().unwrap_or_default();
            assert!(error.starts_with("expected '=' or '<-'"), "{cfg}: {error}");
        }
    }

    #[test]
    fn a_directive_that_would_change_the_verdict_is_an_error() {
        for directive in ["_POSSIBLE", "_PERIODIC"] {
            for before in ["", "CONSTANT c = 1\n"] {
                assert_eq!(
                    parse_cfg(&format!("{before}{directive} Q")).err(),
                    Some(format!("the directive {directive} is not supported"))
                );
            }
        }
    }

    /// TLC 1.8.0 prints `c` as the model value of that name for each.
    #[test]
    fn a_directive_name_is_a_model_value_where_a_value_is_expected() {
        for name in ["INIT", "ALIAS", "_PERIODIC", "_POSSIBLE"] {
            let model = Value::Model(Arc::from(name));
            assert_eq!(parse_constant_value(name), Some(model.clone()));
            assert_eq!(
                parse_constant_value(&format!("{{{name}}}")),
                Some(Value::set([model].into_iter().collect()))
            );
            assert!(parse_cfg(&format!("CONSTANT c = {name}\nINIT Init")).is_ok());
        }
    }

    #[test]
    fn parse_constant_value_booleans() {
        assert_eq!(parse_constant_value("TRUE"), Some(Value::Bool(true)));
        assert_eq!(parse_constant_value("FALSE"), Some(Value::Bool(false)));
    }

    #[test]
    fn parse_constant_value_strings() {
        assert_eq!(
            parse_constant_value("\"hello\""),
            Some(Value::Str("hello".into()))
        );
    }

    #[test]
    fn parse_constant_value_sets() {
        let mut expected = BTreeSet::new();
        expected.insert(Value::Model("a".into()));
        expected.insert(Value::Model("b".into()));
        assert_eq!(parse_constant_value("{a,b}"), Some(Value::set(expected)));
    }

    #[test]
    fn parse_constant_value_model_value() {
        assert_eq!(
            parse_constant_value("myVal"),
            Some(Value::Model("myVal".into()))
        );
    }

    #[test]
    fn parse_constant_value_tuple() {
        assert_eq!(
            parse_constant_value("<<1, 2, 3>>"),
            Some(Value::tuple(vec![
                Value::Int(1),
                Value::Int(2),
                Value::Int(3)
            ]))
        );
        assert_eq!(parse_constant_value("<<>>"), Some(Value::tuple(vec![])));
        assert_eq!(
            parse_constant_value(r#"<<"a", TRUE, x>>"#),
            Some(Value::tuple(vec![
                Value::Str("a".into()),
                Value::Bool(true),
                Value::Model("x".into())
            ]))
        );
    }

    #[test]
    fn parse_constant_value_record() {
        let mut fields = BTreeMap::new();
        fields.insert(Arc::from("a"), Value::Int(1));
        fields.insert(Arc::from("b"), Value::Int(2));
        assert_eq!(
            parse_constant_value("[a |-> 1, b |-> 2]"),
            Some(Value::record(fields))
        );
    }

    #[test]
    fn parse_constant_value_function() {
        let mut m = BTreeMap::new();
        m.insert(Value::Model("a".into()), Value::Int(1));
        m.insert(Value::Model("b".into()), Value::Int(2));
        assert_eq!(
            parse_constant_value("a :> 1 @@ b :> 2"),
            Some(Value::func(m.clone()))
        );
        let single = {
            let mut s = BTreeMap::new();
            s.insert(Value::Int(1), Value::Str("one".into()));
            s
        };
        assert_eq!(
            parse_constant_value("1 :> \"one\""),
            Some(Value::func(single))
        );
    }

    #[test]
    fn parse_constant_value_function_merge_is_left_biased() {
        let mut m = BTreeMap::new();
        m.insert(Value::Model("a".into()), Value::Int(1));
        assert_eq!(
            parse_constant_value("a :> 1 @@ a :> 9"),
            Some(Value::func(m))
        );
    }

    #[test]
    fn parse_constant_value_nested_shapes() {
        let mut inner = BTreeMap::new();
        inner.insert(
            Arc::from("x"),
            Value::tuple(vec![Value::Int(1), Value::Int(2)]),
        );
        assert_eq!(
            parse_constant_value("[x |-> <<1, 2>>]"),
            Some(Value::record(inner))
        );
    }

    #[test]
    fn parse_constant_value_rejects_function_set() {
        assert_eq!(parse_constant_value("[S -> T]"), None);
    }

    #[test]
    fn parse_constant_value_rejects_trailing_garbage() {
        assert_eq!(parse_constant_value("1 2"), None);
        assert_eq!(parse_constant_value("<<1, 2"), None);
        assert_eq!(parse_constant_value("[a |-> 1"), None);
    }

    #[test]
    fn parse_cfg_function_and_record_constants() {
        let input = "CONSTANT F = d1 :> 1 @@ d2 :> 2\nCONSTANT R = [hp |-> 100, mp |-> 50]";
        let cfg = parse_cfg(input).unwrap();
        let mut f = BTreeMap::new();
        f.insert(Value::Model("d1".into()), Value::Int(1));
        f.insert(Value::Model("d2".into()), Value::Int(2));
        assert_eq!(cfg.constants[0].1, Value::func(f));
        let mut r = BTreeMap::new();
        r.insert(Arc::from("hp"), Value::Int(100));
        r.insert(Arc::from("mp"), Value::Int(50));
        assert_eq!(cfg.constants[1].1, Value::record(r));
    }

    #[test]
    fn parse_multiple_constants_sections() {
        let input = "CONSTANT\nA = 1\nCONSTANT\nB = 2";
        let cfg = parse_cfg(input).unwrap();
        assert_eq!(cfg.constants.len(), 2);
        assert_eq!(cfg.constants[0].0.as_ref(), "A");
        assert_eq!(cfg.constants[1].0.as_ref(), "B");
    }

    #[test]
    fn parse_set_of_strings() {
        let input = r#"CONSTANT S = {"a", "b", "c"}"#;
        let cfg = parse_cfg(input).unwrap();
        let mut expected = BTreeSet::new();
        expected.insert(Value::Str("a".into()));
        expected.insert(Value::Str("b".into()));
        expected.insert(Value::Str("c".into()));
        assert_eq!(cfg.constants[0].1, Value::set(expected));
    }

    #[test]
    fn parse_escaped_quotes_in_string() {
        let input = r#"CONSTANT S = {"hello\"world", "ok"}"#;
        let cfg = parse_cfg(input).unwrap();
        let mut expected = BTreeSet::new();
        expected.insert(Value::Str(r#"hello\"world"#.into()));
        expected.insert(Value::Str("ok".into()));
        assert_eq!(cfg.constants[0].1, Value::set(expected));
    }

    #[test]
    fn split_top_level_escaped_quotes() {
        let result = split_top_level(r#""hello\"world","ok""#, ',');
        assert_eq!(result, vec![r#""hello\"world""#, r#""ok""#]);
    }

    #[test]
    fn apply_config_symmetry_permutations() {
        let mut spec = Spec {
            vars: vec![],
            init: None,
            next: None,
            invariants: vec![],
            invariant_names: vec![],
            definitions: std::collections::BTreeMap::new(),
            instances: vec![],
            extends: vec![],
            fairness: vec![],
            assumes: vec![],
            assume_sites: vec![],
            quantified_fairness: vec![],
            liveness_properties: vec![],
            safety_properties: vec![],
            temporal_assumptions: vec![],
            constants: vec![],
            constant_substitutions: vec![],
            constant_operators: Default::default(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_definitions: Default::default(),
            operator_arities: Default::default(),
            written_conjuncts: Default::default(),
            specification_names: Vec::new(),
            selections: Default::default(),
            definition_sites: Default::default(),
            written_names: Default::default(),
            nested: None,
            nested_modules: Default::default(),
            specification_init: None,
            slash_uses: Default::default(),
        };
        spec.definitions.insert(
            Arc::from("Perms"),
            (
                vec![],
                Expr::Permutations(Box::new(Expr::Var(Arc::from("RM")))).into(),
            ),
        );

        let cfg = parse_cfg("SYMMETRY Perms").unwrap();
        let mut domains = Env::new();
        let mut checker_config = CheckerConfig::default();

        apply_config(
            &cfg,
            &mut spec,
            &mut domains,
            &mut checker_config,
            &[],
            &[],
            false,
        )
        .unwrap();

        assert!(checker_config.symmetric_constants.is_empty());
        assert_eq!(
            checker_config.symmetry_definition,
            Some((
                Arc::from("Perms"),
                Expr::Permutations(Box::new(Expr::Var(Arc::from("RM")))),
                Some(1)
            ))
        );
    }

    #[test]
    fn apply_config_eventually_property_keeps_its_eventually_shape() {
        let mut spec = Spec {
            vars: vec![Arc::from("x")],
            init: None,
            next: None,
            invariants: vec![],
            invariant_names: vec![],
            definitions: std::collections::BTreeMap::new(),
            instances: vec![],
            extends: vec![],
            fairness: vec![],
            assumes: vec![],
            assume_sites: vec![],
            quantified_fairness: vec![],
            liveness_properties: vec![],
            safety_properties: vec![],
            temporal_assumptions: vec![],
            constants: vec![],
            constant_substitutions: vec![],
            constant_operators: Default::default(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_definitions: Default::default(),
            operator_arities: Default::default(),
            written_conjuncts: Default::default(),
            specification_names: Vec::new(),
            selections: Default::default(),
            definition_sites: Default::default(),
            written_names: Default::default(),
            nested: None,
            nested_modules: Default::default(),
            specification_init: None,
            slash_uses: Default::default(),
        };

        let inner = Expr::Eq(
            Box::new(Expr::Var(Arc::from("x"))),
            Box::new(Expr::Lit(Value::Int(1))),
        );
        spec.definitions.insert(
            Arc::from("Eventually1"),
            (vec![], Expr::Eventually(Box::new(inner.clone())).into()),
        );

        let cfg = parse_cfg("PROPERTY Eventually1").unwrap();
        let mut domains = Env::new();
        let mut checker_config = CheckerConfig::default();

        apply_config(
            &cfg,
            &mut spec,
            &mut domains,
            &mut checker_config,
            &[],
            &[],
            false,
        )
        .unwrap();

        assert!(checker_config.check_liveness);
        assert_eq!(spec.liveness_properties.len(), 1);
        assert_eq!(
            format!("{:?}", spec.liveness_properties[0].formula),
            format!("{:?}", Expr::Eventually(Box::new(inner))),
            "<>P must stay distinct from a bare P, which the checker reads as []<>P"
        );
    }

    #[test]
    fn apply_config_leads_to_property_preserved() {
        let mut spec = Spec {
            vars: vec![Arc::from("x")],
            init: None,
            next: None,
            invariants: vec![],
            invariant_names: vec![],
            definitions: std::collections::BTreeMap::new(),
            instances: vec![],
            extends: vec![],
            fairness: vec![],
            assumes: vec![],
            assume_sites: vec![],
            quantified_fairness: vec![],
            liveness_properties: vec![],
            safety_properties: vec![],
            temporal_assumptions: vec![],
            constants: vec![],
            constant_substitutions: vec![],
            constant_operators: Default::default(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_definitions: Default::default(),
            operator_arities: Default::default(),
            written_conjuncts: Default::default(),
            specification_names: Vec::new(),
            selections: Default::default(),
            definition_sites: Default::default(),
            written_names: Default::default(),
            nested: None,
            nested_modules: Default::default(),
            specification_init: None,
            slash_uses: Default::default(),
        };

        let p = Box::new(Expr::Eq(
            Box::new(Expr::Var(Arc::from("x"))),
            Box::new(Expr::Lit(Value::Int(0))),
        ));
        let q = Box::new(Expr::Eq(
            Box::new(Expr::Var(Arc::from("x"))),
            Box::new(Expr::Lit(Value::Int(1))),
        ));
        spec.definitions.insert(
            Arc::from("Leads"),
            (vec![], Expr::LeadsTo(p.clone(), q.clone()).into()),
        );

        let cfg = parse_cfg("PROPERTY Leads").unwrap();
        let mut domains = Env::new();
        let mut checker_config = CheckerConfig::default();

        apply_config(
            &cfg,
            &mut spec,
            &mut domains,
            &mut checker_config,
            &[],
            &[],
            false,
        )
        .unwrap();

        assert_eq!(spec.liveness_properties.len(), 1);
        assert!(matches!(
            spec.liveness_properties[0].formula,
            Expr::LeadsTo(_, _)
        ));
    }

    #[test]
    fn apply_config_specification_resolves_init_next() {
        let mut spec = Spec {
            vars: vec![Arc::from("x")],
            init: None,
            next: None,
            invariants: vec![],
            invariant_names: vec![],
            definitions: std::collections::BTreeMap::new(),
            instances: vec![],
            extends: vec![],
            fairness: vec![],
            assumes: vec![],
            assume_sites: vec![],
            quantified_fairness: vec![],
            liveness_properties: vec![],
            safety_properties: vec![],
            temporal_assumptions: vec![],
            constants: vec![],
            constant_substitutions: vec![],
            constant_operators: Default::default(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_definitions: Default::default(),
            operator_arities: Default::default(),
            written_conjuncts: Default::default(),
            specification_names: Vec::new(),
            selections: Default::default(),
            definition_sites: Default::default(),
            written_names: Default::default(),
            nested: None,
            nested_modules: Default::default(),
            specification_init: None,
            slash_uses: Default::default(),
        };

        let init_expr = Expr::Var(Arc::from("MyInit"));
        let next_expr = Expr::Var(Arc::from("MyNext"));
        let spec_body = Expr::And(
            Box::new(init_expr.clone()),
            Box::new(Expr::BoxAction(
                Box::new(next_expr.clone()),
                Box::new(Expr::Var(Arc::from("x"))),
            )),
        );
        spec.definitions
            .insert(Arc::from("Spec"), (vec![], spec_body.into()));

        let cfg = parse_cfg("SPECIFICATION Spec").unwrap();
        let mut domains = Env::new();
        let mut checker_config = CheckerConfig::default();

        apply_config(
            &cfg,
            &mut spec,
            &mut domains,
            &mut checker_config,
            &[],
            &[],
            false,
        )
        .unwrap();

        assert_eq!(
            format!("{:?}", spec.init.unwrap()),
            format!("{init_expr:?}")
        );
        assert_eq!(
            format!("{:?}", spec.next.unwrap()),
            format!("{next_expr:?}")
        );
    }

    #[test]
    fn apply_config_specification_inlined_multi_var() {
        let mut spec = Spec {
            vars: vec![Arc::from("x"), Arc::from("y")],
            init: None,
            next: None,
            invariants: vec![],
            invariant_names: vec![],
            definitions: std::collections::BTreeMap::new(),
            instances: vec![],
            extends: vec![],
            fairness: vec![],
            assumes: vec![],
            assume_sites: vec![],
            quantified_fairness: vec![],
            liveness_properties: vec![],
            safety_properties: vec![],
            temporal_assumptions: vec![],
            constants: vec![],
            constant_substitutions: vec![],
            constant_operators: Default::default(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_definitions: Default::default(),
            operator_arities: Default::default(),
            written_conjuncts: Default::default(),
            specification_names: Vec::new(),
            selections: Default::default(),
            definition_sites: Default::default(),
            written_names: Default::default(),
            nested: None,
            nested_modules: Default::default(),
            specification_init: None,
            slash_uses: Default::default(),
        };

        let init_part_1 = Expr::In(
            Box::new(Expr::Var(Arc::from("x"))),
            Box::new(Expr::SetEnum(vec![Expr::Lit(Value::Int(1))])),
        );
        let init_part_2 = Expr::In(
            Box::new(Expr::Var(Arc::from("y"))),
            Box::new(Expr::SetEnum(vec![Expr::Lit(Value::Bool(true))])),
        );
        let next_expr = Expr::Var(Arc::from("SomeNext"));
        let spec_body = Expr::And(
            Box::new(Expr::And(
                Box::new(init_part_1.clone()),
                Box::new(init_part_2.clone()),
            )),
            Box::new(Expr::BoxAction(
                Box::new(next_expr.clone()),
                Box::new(Expr::Var(Arc::from("vars"))),
            )),
        );
        spec.definitions
            .insert(Arc::from("Spec"), (vec![], spec_body.into()));

        let cfg = parse_cfg("SPECIFICATION Spec").unwrap();
        let mut domains = Env::new();
        let mut checker_config = CheckerConfig::default();

        apply_config(
            &cfg,
            &mut spec,
            &mut domains,
            &mut checker_config,
            &[],
            &[],
            false,
        )
        .unwrap();

        let expected_init = Expr::And(Box::new(init_part_1), Box::new(init_part_2));
        assert_eq!(spec.init.unwrap(), expected_init);
        assert_eq!(spec.next.unwrap(), next_expr);
    }

    #[test]
    fn specification_must_have_exactly_one_next_state_relation() {
        let apply = |spec_name: &str| {
            let mut spec = crate::parser::parse(
                "---- MODULE M ----\n\
                 EXTENDS Naturals\n\
                 VARIABLE x\n\
                 Init == x = 0\n\
                 Next == x' = (x + 1) % 3\n\
                 BoxNext == [][Next]_x\n\
                 Two == Init /\\ [][Next]_x /\\ [][x' > x]_x\n\
                 TwoViaDefinition == Init /\\ BoxNext /\\ [][x' > x]_x\n\
                 ViaDefinition == Init /\\ BoxNext\n\
                 ====",
            )
            .unwrap();
            let cfg = parse_cfg(&format!("SPECIFICATION {spec_name}")).unwrap();
            apply_config(
                &cfg,
                &mut spec,
                &mut Env::new(),
                &mut CheckerConfig::default(),
                &[],
                &[],
                false,
            )
            .map(|_| spec.next)
        };
        for two in ["Two", "TwoViaDefinition"] {
            let error = apply(two).unwrap_err();
            assert!(
                error.contains("2 conjuncts of the form [][Next]_v"),
                "{two}: {error}"
            );
        }
        assert!(
            apply("ViaDefinition").unwrap().is_some(),
            "a [][Next]_v conjunct reached through a definition is the next-state relation"
        );
    }

    #[test]
    fn apply_config_specification_missing_box_action_errors() {
        let mut spec = Spec {
            vars: vec![Arc::from("x")],
            init: None,
            next: None,
            invariants: vec![],
            invariant_names: vec![],
            definitions: std::collections::BTreeMap::new(),
            instances: vec![],
            extends: vec![],
            fairness: vec![],
            assumes: vec![],
            assume_sites: vec![],
            quantified_fairness: vec![],
            liveness_properties: vec![],
            safety_properties: vec![],
            temporal_assumptions: vec![],
            constants: vec![],
            constant_substitutions: vec![],
            constant_operators: Default::default(),
            operator_overrides: Default::default(),
            theorem_names: Default::default(),
            infix_symbols: Default::default(),
            local_definitions: Default::default(),
            operator_arities: Default::default(),
            written_conjuncts: Default::default(),
            specification_names: Vec::new(),
            selections: Default::default(),
            definition_sites: Default::default(),
            written_names: Default::default(),
            nested: None,
            nested_modules: Default::default(),
            specification_init: None,
            slash_uses: Default::default(),
        };

        spec.definitions.insert(
            Arc::from("Spec"),
            (vec![], Expr::Var(Arc::from("Init")).into()),
        );

        let cfg = parse_cfg("SPECIFICATION Spec").unwrap();
        let mut domains = Env::new();
        let mut checker_config = CheckerConfig::default();

        let result = apply_config(
            &cfg,
            &mut spec,
            &mut domains,
            &mut checker_config,
            &[],
            &[],
            false,
        );
        assert!(result.is_err());
        assert!(result.unwrap_err().contains("expected Init /\\"));
    }

    fn specification_fairness(spec_body: &str) -> Result<usize, String> {
        let module = format!(
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nSpec == {spec_body}\n===="
        );
        let mut spec = crate::parser::parse(&module).unwrap();
        let cfg = parse_cfg("SPECIFICATION Spec").unwrap();
        apply_config(
            &cfg,
            &mut spec,
            &mut Env::new(),
            &mut CheckerConfig::default(),
            &[],
            &[],
            false,
        )
        .map(|_| spec.fairness.len())
    }

    #[test]
    fn label_on_a_fairness_conjunct_of_the_specification_is_read_through() {
        let fairness =
            specification_fairness("Init /\\ [][Next]_x /\\ (fair :: WF_x(Next))").unwrap();
        assert_eq!(fairness, 1);
    }

    #[test]
    fn label_over_the_next_state_relation_is_not_read_through() {
        for body in [
            "Init /\\ (step :: [][Next]_x)",
            "whole :: Init /\\ [][Next]_x",
        ] {
            let error = specification_fairness(body).unwrap_err();
            assert!(error.contains("expected Init /\\"), "{body}: {error}");
        }
    }
}
