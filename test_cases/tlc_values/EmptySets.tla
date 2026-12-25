---- MODULE EmptySets ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Interval == x = 0 => "a" \notin 1..x
Field == [f |-> "a"] \notin [f : 1..x]
Item == <<"a">> \notin [1..1 -> 1..x]
Difference == "b" \notin ({1} \ Nat) /\ TRUE \notin ({x, 0} \ Int)
IntervalDifference == "b" \notin ((1..3) \ Nat)
Intersection == "b" \notin ({-1} \cap Nat) /\ "b" \notin (Nat \cap {-1})
NotEmptyInterval == "a" \notin 0..x
NotEmptyDifference == "b" \notin ({1, -1} \ Nat)
NotEmptyIntersection == "b" \notin ({1} \cap Nat)
InfiniteDifference == "b" \notin (Nat \ {1})
====
