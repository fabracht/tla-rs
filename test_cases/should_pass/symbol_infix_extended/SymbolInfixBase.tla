---- MODULE SymbolInfixBase ----
EXTENDS Naturals
a :> b == a * 10 + b
a @@ b == a * 100 + b
a \oplus b == a * 1000 + b
a ** b == a + b
====
