---- MODULE UnreachedArgument ----
EXTENDS Naturals
VARIABLE x
f[a \in {0, 1}, d \in {"Up"}] == a
A(v) == /\ x = 5 /\ v = 0 /\ x' = x
B == x' = 1 - x
Spec == x = 0 /\ [][B]_x /\ WF_x(A(f[x, "Stationary"])) /\ WF_x(B)
Prop == []<>(x = 0)
====
