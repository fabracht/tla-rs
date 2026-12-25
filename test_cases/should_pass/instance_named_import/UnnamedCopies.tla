---- MODULE UnnamedCopies ----
EXTENDS Naturals
VARIABLES x, y
INSTANCE CopiesNet WITH v <- x, w <- y
Init == x = 0 /\ y = 0
Next == \/ Q(1)!Step /\ x' = x
        \/ Step /\ y' = y
Inv == /\ Val = x /\ L!Val = x
       /\ P(5)!Val = y + 5 /\ P(5)!L!Val = y + 5
       /\ Inside
====
