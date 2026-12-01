---- MODULE selectseq_primed_test ----
EXTENDS Integers, Sequences, TLC
VARIABLES x, y
BigNext(n) == n > x'
A == /\ x < 3
     /\ x' = x + 1
     /\ y' = SelectSeq(<<1,2,3,4>>, BigNext)
Init == x = 0 /\ y = <<>>
Next == A
Inv == TRUE
====
