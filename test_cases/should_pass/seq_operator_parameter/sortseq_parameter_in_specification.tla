---- MODULE sortseq_parameter_in_specification ----
EXTENDS Naturals, Sequences, TLC
VARIABLE x
RECURSIVE Ok(_, _, _)
Ok(T(_, _), s, k) == IF k = 0 THEN SortSeq(s, T) = s ELSE Ok(T, s, k - 1) /\ Ok(T, s, k - 1)
Init == x = 0 /\ Ok(LAMBDA a, b : a < b, <<0, 1>>, 1)
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
Inv == x < 3
====
