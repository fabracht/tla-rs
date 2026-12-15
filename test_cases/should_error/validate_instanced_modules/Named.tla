---- MODULE Named ----
EXTENDS Integers
VARIABLE x
I == INSTANCE inner
Init == x = I!Good
Next == UNCHANGED x
====
