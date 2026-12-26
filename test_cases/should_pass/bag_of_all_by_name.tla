---- MODULE bag_of_all_by_name ----
EXTENDS Integers, Bags
VARIABLES x, y
Add(v) == v + x
AddNext(v) == v + x'
Same(v) == v
Of(Op(_), B) == BagOfAll(Op, B)
Counts == BagOfAll(Add, SetToBag({1, 2}))
Init == x = 0 /\ y = 0
Next ==
  /\ x < 2
  /\ x' \in 1..3
  /\ BagIn(x + 2, BagOfAll(AddNext, SetToBag({1})))
  /\ BagIn(x + 2, BagOfAll(Add, SetToBag({1}))')
  /\ BagIn(x + 2, Of(Add, SetToBag({1}))')
  /\ BagIn(x + 3, Counts')
  /\ UNCHANGED BagOfAll(Same, SetToBag({1}))
  /\ y' = BagCardinality(BagOfAll(Same, SetToBag({x}))')
InvCounts == DOMAIN Counts = {x + 1, x + 2}
Steps == [][Counts' /= Counts]_x
====
