---- MODULE Param ----
EXTENDS Integers
VARIABLE x
P(c) == INSTANCE inner
Init == x = P(1)!Good
Next == UNCHANGED x
====
