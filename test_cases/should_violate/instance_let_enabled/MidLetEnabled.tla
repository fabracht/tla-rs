---- MODULE MidLetEnabled ----
EXTENDS Naturals
VARIABLES q, r
Nested == ENABLED (LET J == INSTANCE AbsT WITH y <- q, w <- r IN ENABLED J!ANext)
Binding == ENABLED (LET J == INSTANCE AbsT WITH y <- q, w <- r IN LET B == ENABLED J!ANext IN B)
Action == ENABLED (LET J == INSTANCE AbsT WITH y <- q, w <- r IN J!ANext)
Parameterized == LET J(p) == INSTANCE AbsT WITH y <- q, w <- p IN ENABLED J(r)!ANext
Step(k) == LET J == INSTANCE AbsT WITH y <- q, w <- r IN J!ANext /\ k = 1
Through == ENABLED Step(1)
All == Nested /\ Binding /\ Action /\ Parameterized /\ Through
Negated == ENABLED (q' = q /\ (LET J == INSTANCE AbsT WITH y <- q, w <- r IN ~ENABLED J!ANext))
====
