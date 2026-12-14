---- MODULE proof_step_definition ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
TypeOK == x \in {0, 1}

THEOREM Typing == Init => TypeOK
<1> InvStep == x = 7
<1>1. Init => TypeOK
  BY DEF Init, TypeOK
<1> QED BY <1>1

Flip(v) == 1 - v
Next == x' = Flip(x)
====
