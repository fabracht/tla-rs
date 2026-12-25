---- MODULE InfixStepShadowed ----
EXTENDS Integers
VARIABLE x

a ** b == a' = b
Both(a) == {x, a} ** {0, 1}
Some(a) == \E n \in 0..1 : ~Both(n)

Init == x = 0
Next == x' \in 0..3 /\ Some([k \in 1..2 |-> x])
====
