---- MODULE symbol_infix_overrides ----
EXTENDS Naturals
VARIABLE x
a :> b == 10 * a + b
a @@ b == 100 * a + b
Init == x = 0
Next == x' = x
InvMapsTo == 2 :> 3 = 23
InvMerge == 1 @@ 2 :> 3 = 123
InvMergeLeft == 1 @@ 2 @@ 3 = 10203
====
