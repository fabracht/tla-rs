---- MODULE symbol_infix_instanced ----
EXTENDS InstancedMiddle
VARIABLE x
Init == x = 0
Next == x' = x
InvMiddle == Middle = <<5, 6, 32, 203>>
InvRoot == <<2 :> 3, 2 @@ 3, 2 (+) 3>> = <<5, 6, 32>>
====
