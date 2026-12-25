---- MODULE LetInfixFairnessProperty ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
I == INSTANCE MidLetInfix WITH q <- x, r <- 0
Ref == I!FairSpec
====
