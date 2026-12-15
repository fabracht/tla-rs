---- MODULE nested_assume_prove ----
EXTENDS Naturals
VARIABLE x
THEOREM T ==
  ASSUME NEW P(_), P(0),
         ASSUME NEW n \in Nat, P(n) PROVE P(n+1)
  PROVE  \A n \in Nat : P(n)
Init == x = 0
Next == UNCHANGED x
====
