---- MODULE operator_parameter_call_doubly_recursive ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
RECURSIVE Ok(_, _, _)
Ok(T(_), s, k) == IF k = 0 THEN T(s[1]) ELSE Ok(T, s, k - 1) /\ Ok(T, s, k - 1)
Init == x = 0 /\ Ok(LAMBDA n : n < 3, <<0, 1>>, 1)
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
Inv == x < 3
====
