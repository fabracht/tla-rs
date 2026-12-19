---- MODULE RefinementUnnamed ----
EXTENDS Naturals
VARIABLE x
IInit == x = 0
INext == x' = 1 - x
ISpec == IInit /\ [][INext]_x
INSTANCE AbsTwo WITH y <- 0, w <- 0
Refinement == Spec
====
