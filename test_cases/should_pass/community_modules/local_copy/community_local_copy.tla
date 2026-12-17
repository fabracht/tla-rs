---- MODULE community_local_copy ----
EXTENDS Naturals, SequencesExt
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == Reverse(<<x, 1>>) = <<x, 1>>
====
