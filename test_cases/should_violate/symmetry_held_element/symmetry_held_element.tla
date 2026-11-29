---- MODULE symmetry_held_element ----
EXTENDS TLC
CONSTANTS Proc, a
VARIABLE x
Init == x \in Proc
Next == x' = x
Spec == Init /\ [][Next]_x
Perms == Permutations(Proc)
Prop == <>[](x = a)
====
