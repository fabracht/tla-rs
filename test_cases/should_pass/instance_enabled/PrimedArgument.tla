---- MODULE PrimedArgument ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE M2 WITH y <- x
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ I!Wrap(x')
====
