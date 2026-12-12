---- MODULE symbol_infix_local_instance ----
EXTENDS LocalInstanceMiddle, Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = x
InvMiddle == Middle = <<5, 203>>
InvRoot == (2 :> 3) = [n \in {2} |-> 3]
====
