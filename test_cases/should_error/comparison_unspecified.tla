---- MODULE comparison_unspecified ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Bound(e) == x = 0 => e
SetsLonger == Bound({1, "a"} = {1})
SetsShorter == Bound({1} = {1, "a"})
Subset == Bound({1, "a"} \subseteq {1})
SubsetOfAll == Bound({"a", "b"} \subseteq {1})
SetsOfSets == Bound({{1}, {"a"}} = {{2}, {"b"}})
MemberFirst == Bound(<<1, 2>> \in {<<1, "a">>, <<3, 4>>})
MemberLast == Bound(<<1, 2>> \in {<<3, 4>>, <<1, "a">>})
MemberShorter == Bound(<<5>> \in {<<>>, <<"a">>})
MemberRecord == Bound([t |-> "p", v |-> 1] \in {[t |-> "p", v |-> "z"], [t |-> "p", v |-> 2]})
MemberOfUnion == Bound("a" \in Nat \cup {"b"})
MemberOfUnionLast == Bound("a" \in {"b"} \cup Nat)
DomainsLonger == Bound([a |-> 1] = [k \in {"a", 2} |-> 1])
====
