---- MODULE symbol_infix_local ----
EXTENDS SymbolInfixLocalBase, Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = x
InvBuiltIn == (7 :> 1) = [n \in {7} |-> 1]
InvLocal == Foo = <<1, 2>>
====
