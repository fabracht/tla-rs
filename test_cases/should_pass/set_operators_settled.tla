---- MODULE set_operators_settled ----
EXTENDS Integers
CONSTANT none
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Mixed == {<<i, IF i % 2 = 0 THEN none ELSE i>> : i \in 1..20}
Pairs(last) == {<<{i}, IF i = 200 THEN "a" ELSE i>> : i \in 1..last}
Functions == [{1, 3} -> 0..3]
Settled ==
    /\ {x, none} \cap {x} = {x}
    /\ {x, none} \ {none} = {x}
    /\ {} \cap {x, "a"} = {}
    /\ {x} \ {} = {x}
    /\ {"a", x} \cap {} = {}
    /\ {<<x, "a">>} \cap {<<x + 1, 3>>} = {}
    /\ {<<x, "a">>} \ {<<x + 1, 3>>} = {<<x, "a">>}
    /\ {<<1, 2>>} \cap {<<1, 2, 3>>} = {}
    /\ {[a |-> x]} \ {[b |-> x]} = {[a |-> x]}
    /\ {{}} \ {{"a"}} = {{}}
    /\ Mixed \ {<<2, none>>} = {<<i, IF i % 2 = 0 THEN none ELSE i>> : i \in 1..20 \ {2}}
    /\ Mixed \cap {<<i, i>> : i \in 1..20} = {<<i, i>> : i \in {j \in 1..20 : j % 2 = 1}}
    /\ (x - 10) \notin Nat \ {u \in {1, 2} : u = x}
    /\ 1 \in (Nat \cup {none}) \ {none}
    /\ none \in (Nat \cup {none}) \ Nat
    /\ x + 1 \in (Nat \cup {none}) \cap (Int \ {x})
    /\ {x - 9, x} \cap (Nat \cup {none}) = {x}
    /\ (x - 10) \notin Nat \cup {none}
    /\ Functions \ {[i \in {1, 3} |-> x]} = {f \in Functions : f[1] # x \/ f[3] # x}
    /\ Pairs(200) \ Pairs(199) = {<<{200}, "a">>}
====
