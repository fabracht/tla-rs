---- MODULE InfixInitArgument ----
EXTENDS Integers
VARIABLES x, y
a \oplus b == a /\ b
Both(Op(_, _), a, b) == Op(a, b)
And(a, b) == a /\ b
Init == \/ (x = 1) \oplus (y = 2)
        \/ x = 3 /\ y = 4
        \/ Both(And, x = 5, y = 6)
        \/ LET a \odot b == a /\ b IN (x = 7) \odot (y = 8)
Next == UNCHANGED <<x, y>>
Inv == y = x + 1
====
