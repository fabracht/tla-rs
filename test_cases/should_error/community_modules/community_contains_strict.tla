---- MODULE community_contains_strict ----
EXTENDS Naturals, SequencesExt
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == ~Contains(<<>>, IF x = 2 THEN CHOOSE n \in {} : TRUE ELSE 1)
====
