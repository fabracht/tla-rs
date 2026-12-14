---- MODULE BrokenModule ----
EXTENDS Integers
VARIABLE x
B == INSTANCE broken
Init == x = 0
Next == UNCHANGED x
====
