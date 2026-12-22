---- MODULE InfiniteSetOperators ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x

Init == x = 1000
Next == x' = 1001 - x

Above == {n \in Nat : n > 5}
Positive == Nat \ {0}
WithZero(S) == S \cup {0}
f[s \in SUBSET Nat] == 1
I == INSTANCE InfiniteSetLib WITH K <- 5
P(K) == INSTANCE InfiniteSetLib

RECURSIVE Sum(_)
Sum(S) == IF S = {} THEN 0 ELSE LET e == CHOOSE e \in S : TRUE IN e + Sum(S \ {e})

InvFiniteSide ==
  /\ Nat \cap {1000} = {1000}
  /\ {x, -x} \cap Nat = {x}
  /\ {x, -x} \ Nat = {-x}
  /\ {1000} \ Int = {}
  /\ Cardinality(Nat \cap {1000}) = 1
  /\ \E n \in Nat \cap {1000} : TRUE
  /\ {n + 1 : n \in Nat \cap {1000}} = {1001}
  /\ Sum(Nat \cap {1000, 5, -5}) = 1005
  /\ Above \cap 900..1000 = 900..1000
  /\ 900..1000 \ {n \in Nat : n > 950} = 900..950
  /\ [{1} -> Nat] \cap {[i \in {1} |-> 1000]} = {[i \in {1} |-> 1000]}
  /\ (SUBSET Nat) \cap {{1000}, {-1}} = {{1000}}
  /\ {<<1>>, <<2>>} \ Seq({1}) = {<<2>>}
  /\ STRING \cap {"a"} = {"a"}

InvMembership ==
  /\ 1000 \in ({n \in Nat : n > 5} \cup {0})
  /\ 1000 \in Above \cup {0}
  /\ ~(3 \in Above \cup {0})
  /\ 1000 \in WithZero(Above)
  /\ 1000 \in WithZero(Nat)
  /\ LET B == Positive IN 1000 \in B
  /\ LET B == {n \in Nat : n > 5} IN 1000 \in B /\ ~(5 \in B)
  /\ 1000 \in IF x > 0 THEN Above ELSE {}
  /\ 1000 \in CASE x > 0 -> Above [] OTHER -> {}
  /\ {1000} \subseteq Above
  /\ <<1000>> \in Seq(Above)
  /\ <<1000, 6>> \in Above \X Above

InvDomain ==
  /\ {} \in DOMAIN [s \in SUBSET Nat |-> 1]
  /\ {1000} \in DOMAIN f
  /\ ~({-1} \in DOMAIN f)
  /\ <<>> \in DOMAIN [s \in Seq({1}) |-> <<1>>[x + 5]]
  /\ 1000 \in DOMAIN [n \in {m \in Nat : m > 0} |-> 1]
  /\ 1000 \in DOMAIN [n \in Nat \ {0} |-> 1]

InvInstance ==
  /\ 1000 \in I!Above
  /\ 1000 \in I!AboveOf(7) \cup {0}
  /\ ~(7 \in I!AboveOf(7))
  /\ I!Has(Above, 1000)
  /\ I!Common(Above, {5, 1000}) = {1000}
  /\ 1000 \in P(5)!Above
  /\ {1000} \subseteq P(3)!AboveOf(4)
  /\ P(5)!Has(I!Above, 1000)
  /\ P({n \in Nat : n > 5})!Holds(1000)
  /\ LET B == I!AboveOf(7) IN 1000 \in B

InvSameSet ==
  /\ Nat = Nat
  /\ Nat # Int
  /\ ~IsFiniteSet(Nat)
====
