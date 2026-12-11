---- MODULE many_operator_arguments ----
EXTENDS Integers
VARIABLE x
A1(v) == v < 1 + 10
A2(v) == v < 2 + 10
A3(v) == v < 3 + 10
A4(v) == v < 4 + 10
A5(v) == v < 5 + 10
A6(v) == v < 6 + 10
A7(v) == v < 7 + 10
A8(v) == v < 8 + 10
A9(v) == v < 9 + 10
RECURSIVE R(_, _)
R(T(_), k) == IF k = 0 THEN T(k) ELSE TRUE /\ R(A1, k - 1) /\ R(A2, k - 1) /\ R(A3, k - 1) /\ R(A4, k - 1) /\ R(A5, k - 1) /\ R(A6, k - 1) /\ R(A7, k - 1) /\ R(A8, k - 1) /\ R(A9, k - 1)
Init == x = 0
Next == x' = (x + 1) % 3 /\ R(LAMBDA n : n < 3, 1)
Spec == Init /\ [][Next]_x
Inv == x < 3
====
