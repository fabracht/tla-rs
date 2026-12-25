---- MODULE InfixBesideConstant ----
EXTENDS Naturals
VARIABLE x
a \oplus b == 0
Written == INSTANCE InfixBesideConstantOuter
Extended == INSTANCE InfixBesideConstantExtends
Instanced == INSTANCE InfixBesideConstantInstances
Init == x = 0
Next == x' = x
Inv == /\ Written!I!V = 712
       /\ Extended!I!V = 712
       /\ Instanced!I!V = 712
====
