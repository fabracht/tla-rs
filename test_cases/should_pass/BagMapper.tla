---- MODULE BagMapper ----
EXTENDS Integers, Bags
CONSTANT k
Add(v) == v + k
MapBag(F(_), S) == BagOfAll(F, SetToBag(S))
====
