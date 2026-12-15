---- MODULE nested_assume_then_assume ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
THEOREM T ==
  ASSUME NEW P(_), P(0),
         ASSUME NEW n \in Nat, P(n) PROVE P(n+1)
  PROVE  \A n \in Nat : P(n)
ASSUME N > 5
Init == x = 0
Next == UNCHANGED x
====
