---- MODULE symbol_infix_extended ----
EXTENDS SymbolInfixMiddle
VARIABLE x
Init == x = 1
Next == x' = x
InvMapsTo == (x :> 2) = 12
InvMerge == (x @@ 2) = 102
InvOplus == (x \oplus 2) = 1002
InvMixed == x :> 2 ** 3 = 15
InvMiddle == MiddleMapsTo = 12 /\ MiddleMerge = 102
====
