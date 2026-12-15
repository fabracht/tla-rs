---- MODULE module_scoped_substituted_constant ----
EXTENDS Naturals
CONSTANT N
VARIABLES y
MyN == 5
I == INSTANCE MSSCInc WITH K <- N
Init == y = I!Op
Next == UNCHANGED y
Replaced == y = 5
====
