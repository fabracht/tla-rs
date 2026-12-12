---- MODULE symbol_infix_identifier_instance ----
EXTENDS IdentInstMiddle
VARIABLE x
Init == x = 0
Next == x' = x
Inv == M = <<1, 2>>
====
