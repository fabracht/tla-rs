---- MODULE EmptySets ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Interval == x = 0 => "a" \notin 1..x
Field == [f |-> "a"] \notin [f : 1..x]
Item == <<"a">> \notin [1..1 -> 1..x]
Difference == "b" \notin ({1} \ Nat) /\ TRUE \notin ({x, 0} \ Int)
IntervalDifference == "b" \notin ((1..3) \ Nat)
Intersection == "b" \notin ({-1} \cap Nat) /\ "b" \notin (Nat \cap {-1})
Included == ~({"b"} \subseteq ({1} \ Nat))
Listed == IF PrintT("listed") THEN {1, "c"} ELSE {}
UnionOperand == "b" \in ((Listed \ Nat) \cup {"b"})
DifferenceOperand == 1 \notin ({} \ (Listed \cap Nat))
RecordPart == [f |-> "b", g |-> 1] \notin [f : Listed \ Nat, g : {2}]
Large == 0..2000000000
LargeIntersection == "b" \notin (Nat \cap (0..2000000000))
LargeDefinition == "b" \notin (Large \cap Nat)
LargeRest == "b" \notin ((0..2000000000) \ Nat)
NotEmptyInterval == "a" \notin 0..x
NotEmptyDifference == "b" \notin ({1, -1} \ Nat)
NotEmptyIntersection == "b" \notin ({1} \cap Nat)
InfiniteDifference == "b" \notin (Nat \ {1})
====
