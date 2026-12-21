---- MODULE UnreachedLetWeak ----
EXTENDS Naturals
VARIABLE x
f[a \in {0, 1}, d \in {"Up"}] == a
A == LET g == f[x, "Stationary"] IN /\ x = 5 /\ g = 0 /\ x' = x
B == x' = 1 - x
Spec == x = 0 /\ [][A \/ B]_x /\ WF_x(A) /\ WF_x(B)
Prop == []<>(x = 0)
====
