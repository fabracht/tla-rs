---- MODULE LetFairnessProperty ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
I == INSTANCE MidLetProperty WITH q <- x, r <- 0
Ref == I!FairSpec
====
