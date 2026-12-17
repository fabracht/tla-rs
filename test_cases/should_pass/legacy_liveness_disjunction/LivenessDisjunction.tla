---- MODULE LivenessDisjunction ----
EXTENDS Naturals
VARIABLES p
Init == p = 0
Next == p < 4 /\ p' = p + 1
Spec == Init /\ [][Next]_p /\ WF_p(Next)
EventuallyOr == <>(p = 7) \/ <>(p = 4)
InfinitelyOftenOr == []<>(p = 7) \/ []<>(p = 4)
QuantifiedOr == \A x \in {1, 2} : []<>(p = 7) \/ []<>(p >= x)
NegatedAnd == ~(<>[](p # 4) /\ <>[](p # 7))
====
