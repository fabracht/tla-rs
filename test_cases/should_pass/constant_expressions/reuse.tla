---- MODULE reuse ----
EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANT N

VARIABLE x

Low == INSTANCE Shared WITH Limit <- 2
High == INSTANCE Shared WITH Limit <- 7

Weight[i \in 0..3] == IF i = 0 THEN 100 ELSE Weight[i - 1] + 1

FromState[i \in 0..3] == IF i = 0 THEN x ELSE FromState[i - 1] + 1

Below(n) == {i \in 0..9 : i < n}

Largest(S) == CHOOSE m \in S : \A n \in S : n <= m

Apply(Op(_), n) == {Op(i) : i \in 1..n}

Double(i) == 2 * i

Triple(i) == 3 * i

Levels == {i \in 0..99 : i < TLCGet("level")}

Init == x = 1

Next == x < 6 /\ x' = x + 1

Spec == Init /\ [][Next]_x

InvConstant == Cardinality(Below(N)) = 4 /\ Weight[3] = 103

InvState == FromState[3] = x + 3 /\ Cardinality(Below(x)) = x

InvBound == \A n \in 1..5 : Cardinality(Below(n)) = n /\ Largest(Below(n + 1)) = n

InvInstances ==
  /\ Low!Weight[3] = 5
  /\ High!Weight[3] = 10
  /\ Cardinality(Low!Below) = 2
  /\ Cardinality(High!Below) = 7

InvLocal ==
  \A n \in 1..3 :
    LET Count[i \in 0..3] == IF i = 0 THEN n ELSE Count[i - 1] + 1
        Weights == {Count[i] : i \in 0..3}
    IN Count[3] = n + 3 /\ Weights = n..(n + 3)

InvOperators ==
  /\ Apply(Double, 2) = {2, 4}
  /\ Apply(Triple, 2) = {3, 6}
  /\ Apply(LAMBDA i : i + x, 2) = {x + 1, x + 2}

InvLevel == Cardinality(Levels) = x

StepsAreSmall == [][\A n \in 1..2 : Cardinality(Below(x')) = Cardinality(Below(x)) + 1]_x
====
