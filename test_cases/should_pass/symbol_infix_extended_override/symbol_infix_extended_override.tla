---- MODULE symbol_infix_extended_override ----
EXTENDS OverrideMiddle
VARIABLE x
Four == 4
Init == x = 0
Next == x' = x
InvMiddle == Val = <<4, 1>>
InvRoot == (N :> 2) = <<4, 2>>
====
