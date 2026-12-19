---- MODULE qualified_standard_infix ----
EXTENDS Naturals, TLC, Bags
VARIABLE x
I == INSTANCE StandardOps
N == INSTANCE Naturals
Init == x = I!+(1, 2)
Next == UNCHANGED x
Inv == /\ x = 3
       /\ I!-(5, 2) = 3
       /\ N!+(1, 2) = 3
       /\ I!*(2, 3) = 6
       /\ I!..(1, 3) = {1, 2, 3}
       /\ I!<(1, 2)
       /\ ~I!\leq(2, 1)
       /\ I!%(7, 3) = 1
       /\ I!\div(7, 2) = 3
       /\ I!^(2, 3) = 8
       /\ I!\o(<<1>>, <<2>>) = <<1, 2>>
       /\ I!:>(1, 2) = [i \in {1} |-> 2]
       /\ I!@@(1 :> 2, 3 :> 4) = (1 :> 2 @@ 3 :> 4)
       /\ I!(+)(SetToBag({1}), SetToBag({1})) = (1 :> 2)
       /\ I!(-)(SetToBag({1}), SetToBag({1})) = EmptyBag
       /\ I!\sqsubseteq(SetToBag({1}), SetToBag({1}))
====
