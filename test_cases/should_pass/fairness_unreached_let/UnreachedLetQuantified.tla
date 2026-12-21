---- MODULE UnreachedLetQuantified ----
EXTENDS Naturals
VARIABLE x
f[a \in {0, 1}, d \in {"Up"}] == a
A(p) == LET g == f[p, "Stationary"] IN /\ x = 5 /\ g = 0 /\ x' = p
B == x' = 1 - x
Spec == x = 0 /\ [][B \/ \E p \in {0, 1} : A(p)]_x /\ (\A p \in {0, 1} : WF_x(A(p))) /\ WF_x(B)
Prop == []<>(x = 0)
====
