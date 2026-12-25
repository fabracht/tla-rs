---- MODULE InfixWrapped ----
EXTENDS Integers
VARIABLE x
a ** b == a' = b
a ++ b == a' > b
Set(a, b) == a ** b
Above(a, b) == a ++ b
Keep(a) == Set(a, a) \/ UNCHANGED a
Init == x = 0
Guarded == x' \in 0..3 /\ x = 0 /\ (IF Set(x, 1) THEN TRUE ELSE x' = 3)
Refused == x' \in 0..3 /\ x = 1 /\ ~Set(x, 1) /\ ~Set(x, 0) /\ ~Set(x, 3)
Either == x' \in 0..4 /\ x = 2 /\ \E i \in 3..4 : Above(x, i)
Named == LET q == x IN q = 4 /\ (q ** (q + 1))
Next == Guarded \/ Refused \/ Either \/ Named
Steps == [][LET q == x IN (Set(q, 1) \/ Set(q, 2) \/ Set(q, 3) \/ Set(q, 4) \/ Set(q, 5)) /\ ~Keep(q)]_x
CanStep == x # 0 \/ ENABLED (LET q == x IN Set(q, 1) /\ q' # 3)
====
