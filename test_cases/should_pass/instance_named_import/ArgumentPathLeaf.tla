---- MODULE ArgumentPathLeaf ----
EXTENDS Naturals
VARIABLE d
NotOneToThree == \A x \in 1..3 : x # d
====
