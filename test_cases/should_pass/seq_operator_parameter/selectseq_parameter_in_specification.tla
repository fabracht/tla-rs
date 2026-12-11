---- MODULE selectseq_parameter_in_specification ----
EXTENDS Naturals, Sequences
VARIABLE x
RECURSIVE Ok(_, _, _)
Ok(T(_), s, k) == IF k = 0 THEN SelectSeq(s, T) = s ELSE Ok(T, s, k - 1) /\ Ok(T, s, k - 1)
Init == x = 0 /\ Ok(LAMBDA n : n < 3, <<0, 1>>, 1)
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
Inv == x < 3
====
