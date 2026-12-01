---- MODULE M ----
EXTENDS Naturals
CONSTANT K
THEOREM MT == K + 1 > K
ASSUME MA == K >= 0
Ok == MT /\ MA
====
