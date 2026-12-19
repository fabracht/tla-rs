---- MODULE subexpression_positional_conjunct ----
EXTENDS Naturals
VARIABLE x
TypeOK == /\ x \in 0..3
          /\ x < 2
Step == \/ x < 2 /\ x' = x + 1
        \/ x = 2 /\ x' = 0
        \/ x' = 99
Init == x = 0
Next == Step!1 \/ Step!2
Bounded == TypeOK!2
====
