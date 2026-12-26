---- MODULE bag_of_all_nested ----
EXTENDS Integers, Bags
VARIABLE x
K(p) == INSTANCE BagMapper WITH k <- p
MapBag(F(_), S) == BagOfAll(F, SetToBag(S))
Shifted(q) == LET W(w) == K(q)!Add(w) IN BagOfAll(W, SetToBag({5}))
Init == x = 0
Next == UNCHANGED x
Nested == SetToBag({SetToBag({6})})
InvInstance == K(1)!MapBag(LAMBDA q : MapBag(LAMBDA w : w + q, {5}), {1}) = Nested
InvOperator == MapBag(LAMBDA q : K(q)!MapBag(LAMBDA w : w + q, {5}), {1}) = Nested
InvLet == BagOfAll(Shifted, SetToBag({1})) = Nested
====
