---- MODULE NestedReplacement ----
EXTENDS Naturals, NestedReplacementLibrary
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Replacement(n) == n + 5
Own == INSTANCE OwnOp
Around == INSTANCE AroundOp
Inv ==
    /\ Own!OwnValue = 1
    /\ Around!AroundValue = 6
    /\ Around!D!DeeperValue = 7
    /\ Op(1) = 6
====
