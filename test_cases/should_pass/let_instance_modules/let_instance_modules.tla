---- MODULE let_instance_modules ----
EXTENDS Naturals, LetModLibA, LetModLibB
VARIABLE y
L == INSTANCE LetModLibA WITH K <- 7
Mine == LET G == INSTANCE LetModInner WITH c <- 99 IN G!A
Init == y = 0
Next == y' = (y + FooA) % 4
Inv == /\ Mine = 198
       /\ FooA = 10
       /\ FooB = 84
       /\ L!FooA = 14
====
