---- MODULE NestedBase ----
EXTENDS Naturals
CONSTANT c0
VARIABLE v
c == c0
Op == /\ v + c > 0
      /\ c * 2
      /\ \A k \in 1..c : k <= c
====
