---- MODULE SpecificationFairness ----
EXTENDS Naturals
VARIABLE x
INSTANCE AbsU WITH y <- x, w <- 0
Live == []<>(x = 1)
====
