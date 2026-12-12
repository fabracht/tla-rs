---- MODULE symbol_infix_identifier_inherited ----
EXTENDS InheritedIdent, InheritedMiddle
VARIABLE x
Init == x = 0
Next == x' = x
Inv == M = <<1, 2>> /\ N = 7 /\ o = 7 /\ <<1>> \o <<2>> = <<1, 2>>
====
