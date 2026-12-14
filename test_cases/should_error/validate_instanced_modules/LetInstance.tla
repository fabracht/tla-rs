---- MODULE LetInstance ----
EXTENDS Integers
VARIABLE x
Init == LET K == INSTANCE inner IN x = K!Good
Next == UNCHANGED x
====
