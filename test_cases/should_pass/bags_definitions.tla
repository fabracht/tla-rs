---- MODULE bags_definitions ----
EXTENDS Integers, Bags, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Id(v) == v
Mapped(F(_), B) == BagOfAll(F, B)
a ** b == a * b
InvNamedOperator == BagOfAll(Id, SetToBag({5, 6})) = SetToBag({5, 6})
InvOperatorParameter == Mapped(LAMBDA v : v \div 2, SetToBag({4, 5})) = (2 :> 2)
InvLetOperator == LET Twice(v) == v ** 2 IN BagOfAll(Twice, SetToBag({4, x})) = SetToBag({8, 0})
InvCountIsKept == BagOfAll(LAMBDA v : v, [a |-> "b"]) = [a |-> "b"]
InvUnionKeepsCount == BagUnion({[a |-> "b"], [c |-> 1]}) = [a |-> "b", c |-> 1]
InvCopies == CopiesIn("a", [a |-> "b"]) = "b" /\ CopiesIn("a", [a |-> 0]) = 0
InvMember == BagIn("a", [a |-> "b"]) /\ BagIn("a", [a |-> 0]) /\ ~BagIn("b", [a |-> 1])
InvZeroIsKept == ([a |-> 1] (+) [b |-> 0]) = [a |-> 1, b |-> 0]
InvZeroIsDropped == ([a |-> 1, b |-> 0] (-) EmptyBag) = [a |-> 1]
InvIncluded == ~([a |-> 0] \sqsubseteq EmptyBag) /\ EmptyBag \sqsubseteq [a |-> 1]
InvOutside == ~(SetToBag({1, 5}) \sqsubseteq SetToBag({1}))
InvMerged == (<<1, 2>> @@ <<3, 4, 5>>) = <<1, 2, 5>> /\ (<<>> @@ [a |-> 1]) = [a |-> 1]
InvEmpty == ~BagIn(x, EmptyBag) /\ BagUnion({}) = EmptyBag /\ SubBag(EmptyBag) = {EmptyBag}
InvLargeCounts == BagCardinality([a |-> 9223372036854775806, b |-> 1]) = 9223372036854775807
====
