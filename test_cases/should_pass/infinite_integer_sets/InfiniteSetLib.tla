---- MODULE InfiniteSetLib ----
EXTENDS Integers
CONSTANT K

Above == {n \in Nat : n > K}
AboveOf(m) == {n \in Nat : n > m}
Has(S, e) == e \in S
Common(S, T) == S \cap T
Holds(e) == e \in K
====
