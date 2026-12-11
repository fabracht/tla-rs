---- MODULE definition_paren_failure ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
Foo == (Init => \EE y : y = x)
Inv ==
  /\ \/ x = 0
     \/ x = 5
  /\ x = 7
====
