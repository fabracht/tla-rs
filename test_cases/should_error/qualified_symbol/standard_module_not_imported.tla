---- MODULE standard_module_not_imported ----
EXTENDS Integers, Sequences
VARIABLE x
I == INSTANCE LocalCat
Init == x = 0
Next == UNCHANGED x
Inv == I!+(1, 2) = 3
====
