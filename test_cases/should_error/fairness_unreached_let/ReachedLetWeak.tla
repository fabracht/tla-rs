---- MODULE ReachedLetWeak ----
EXTENDS Naturals
VARIABLE x
f[a \in {0, 1}, d \in {"Up"}] == a
A == LET g == f[x, "Stationary"] IN /\ x = 1 /\ g = 0 /\ x' = x
B == x' = 1 - x
Spec == x = 0 /\ [][B]_x /\ WF_x(A) /\ WF_x(B)
Prop == []<>(x = 0)
====
