---- MODULE EmptySets ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Interval == x = 0 => "a" \notin 1..x
Field == [f |-> "a"] \notin [f : 1..x]
Item == <<"a">> \notin [1..1 -> 1..x]
Included == ~({"b"} \subseteq (1..x))
NotEmptyInterval == "a" \notin 0..x
====
