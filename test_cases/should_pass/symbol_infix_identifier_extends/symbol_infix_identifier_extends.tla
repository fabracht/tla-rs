---- MODULE symbol_infix_identifier_extends ----
EXTENDS IdentExtMiddle
VARIABLE x
Init == x = 0
Next == x' = x
Inv == M = <<1, 2>>
====
