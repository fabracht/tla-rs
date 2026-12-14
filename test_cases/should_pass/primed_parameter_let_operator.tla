---- MODULE primed_parameter_let_operator ----
EXTENDS Naturals
VARIABLES x, z
RECURSIVE Rec(_, _)
Rec(a, b) == IF b = 0 THEN a ELSE Rec(a, b - 1)
Step(v) == v' = v /\ x' = (LET L(y) == y + v[2] IN L(1))
G(v) == Rec(v, 0) + (LET L(y) == y + v IN L(1))
K(u) == LET w == u IN Rec(w, 0) + (LET L(y) == y + w IN L(1))
Init == x = 0 /\ z = 0
Next == \E y \in {7} : z' = z /\ Step(<<z, y>>)
Inv == x \in {0, 8}
InvCall == \A y \in {7} : G(y) = 15
InvLet == \A y \in {7} : K(y) = 15
====
