---- MODULE InfixArgumentLib ----
Lift(Op(_, _), a, b) == Op(a, b)
LiftInfix(_ \oplus _, a, b) == a \oplus b
====
