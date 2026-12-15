---- MODULE proof_step_definition ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
TypeOK == x \in {0, 1}

THEOREM Typing == Init => TypeOK
<1> InvStep == x = 7
<1>1. Init => TypeOK
  BY DEF Init, TypeOK
<1>2.
  InvNextLine == x = 8
<1>3. TRUE
  OBVIOUS
<1>4. InvAfterObvious == x = 9
<1> QED BY <1>1,
           <1>3

Flip(v) == 1 - v

THEOREM Again == TRUE
<1>1. TRUE
  OBVIOUS
<1> QED BY
  <1>1

Next == x' = Flip(x)
====
