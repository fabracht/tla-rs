---- MODULE let_instance ----
EXTENDS Naturals, LetInstLib
VARIABLE y
L == INSTANCE LetInstLib
M == INSTANCE LetInstInner WITH c <- 1
Step == LET x == y + 1
            C == INSTANCE LetInstCounter
        IN  C!xplus1 - 1
Twice(p) == LET I == INSTANCE LetInstInner WITH c <- p IN I!A
Doubled == {LET I == INSTANCE LetInstInner WITH c <- i IN I!A : i \in 1..3}
Shifted == LET d == y * 10
               I(e) == INSTANCE LetInstInner WITH c <- d + e
           IN  I(1)!A
Chain == LET O == INSTANCE LetInstOuter WITH k <- 4 IN O!J!A
Inner == LET I == INSTANCE LetInstInner WITH c <- 1
         IN  <<I!A, LET I == INSTANCE LetInstInner WITH c <- 7 IN I!A>>
Shadow == LET M == INSTANCE LetInstInner WITH c <- 7 IN M!A
Init == y = 0
Next == LET I == INSTANCE LetInstInner WITH c <- Step IN y' = (I!A + 1) % 5
Inv == /\ Twice(y) = 2 * y
       /\ Doubled = {2, 4, 6}
       /\ Shifted = 20 * y + 2
       /\ Chain = 10
       /\ Inner = <<2, 2>>
       /\ Shadow = 2
       /\ Foo(y) = 2 * y
       /\ Bar = 10
       /\ L!Foo(3) = 6
       /\ L!Bar = 10
====
