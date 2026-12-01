---- MODULE recursive_operator_switching_to_state ----
EXTENDS Integers
VARIABLES x, y
StateOp(v) == x + v
ConstOp(v) == v
RECURSIVE R(_, _)
R(T(_), k) == IF k = 0 THEN T(0) ELSE R(StateOp, k - 1)
f[i \in {0}] == R(ConstOp, 1) + i
Init == x = 0 /\ y = 0
Next == x' = (x + 1) % 3 /\ y' = f'[0]
Inv == y = x
====
