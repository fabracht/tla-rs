---- MODULE growing_operator_argument ----
EXTENDS Integers
VARIABLE x
Pos(T(_), y) == T(y) /\ y >= 0
RECURSIVE Grow(_, _, _)
Grow(T(_), s, k) == IF k = 0 THEN T(s) ELSE Grow(LAMBDA y : Pos(T, y), s, k - 1)
Init == x = 0 /\ Grow(LAMBDA n : n < 3, 1, 0)
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
Inv == x < 3
====
