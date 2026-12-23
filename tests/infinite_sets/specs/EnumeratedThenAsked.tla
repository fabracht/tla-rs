---- MODULE EnumeratedThenAsked ----
EXTENDS Naturals, FiniteSets
VARIABLE x
S == {n \in Nat : n > 5}
Init == x = 0
Next == x < 6 /\ x' = x + 1
W1 == \E n \in S : n = 7 + x
W2 == {n \in S : n < x + 8} # {}
W3 == (S \cap {x, 7}) # {}
W4 == (CHOOSE n \in S : n > x + 6) = x + 7
InvCard1 == W1 /\ (x >= 4 => Cardinality(S) = 95)
InvCard2 == W2 /\ (x >= 4 => Cardinality(S) = 95)
InvCard3 == W3 /\ (x >= 4 => Cardinality(S) = 95)
InvCard4 == W4 /\ (x >= 4 => Cardinality(S) = 95)
InvEq == W1 /\ (x >= 4 => S = 6..100)
InvEqNot == W1 /\ (x >= 4 => S # 6..100)
InvSub == W1 /\ (x >= 4 => S \subseteq 0..100)
InvIn == W1 /\ (x >= 4 => 1000 \in S)
InvNotIn == W1 /\ (x >= 4 => 1000 \notin S)
InvTuple == W1 /\ (x >= 4 => <<S>>[1] # {})
====
