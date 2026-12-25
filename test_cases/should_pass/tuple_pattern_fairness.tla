---- MODULE tuple_pattern_fairness ----
EXTENDS Naturals
VARIABLE x
Steps == {<<0, 1>>, <<1, 2>>, <<2, 0, 0>>}
Move(p, q) == x = p /\ x' = q
Init == x = 0
Next == \E <<p, q>> \in Steps : Move(p, q)

RECURSIVE Fairness(_)
Fairness(n) ==
    IF n = 0 THEN \A <<p, q>> \in Steps : WF_x(Move(p, q)) ELSE Fairness(n - 1)

Spec == Init /\ [][Next]_x /\ \A <<p, q>> \in Steps : WF_x(Move(p, q))
RecursiveSpec == Init /\ [][Next]_x /\ Fairness(2)

RECURSIVE Moves(_)
Moves(n) ==
    IF n = 0
    THEN TRUE
    ELSE (\A <<p, q>> \in {<<n - 1, n>>, <<n, 9, 9>>} : (x = p) ~> (x = q)) /\ Moves(n - 1)

Settles == <>[](x = 2)
Leads == Moves(2)
Fair == \A <<p, q>> \in Steps : WF_x(Move(p, q))
RecursiveFair == Fairness(1)
Unfair == \A <<p, q>> \in {<<2, 0>>} : WF_x(Move(p, q))
====
