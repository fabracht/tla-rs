---- MODULE community_dyadic ----
EXTENDS Integers, DyadicRationals
VARIABLE x
Init == x = <<Half([num |-> -2, den |-> 1]), Add(Half(One), Half(One)), Half([num |-> 6, den |-> 4])>>
Next == UNCHANGED x
Inv == x = <<[num |-> -1, den |-> 1], One, [num |-> 3, den |-> 4]>>
====
