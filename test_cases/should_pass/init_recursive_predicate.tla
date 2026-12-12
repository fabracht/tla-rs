---- MODULE init_recursive_predicate ----
EXTENDS Naturals
VARIABLE x
RECURSIVE IsEven(_)
IsEven(n) == IF n = 0 THEN TRUE ELSE IF n = 1 THEN FALSE ELSE IsEven(n - 2)
Init == x \in 0..5 /\ IsEven(x)
Next == UNCHANGED x
====
