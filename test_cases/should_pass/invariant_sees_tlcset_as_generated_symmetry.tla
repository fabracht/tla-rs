---- MODULE invariant_sees_tlcset_as_generated_symmetry ----
EXTENDS Integers, TLC
CONSTANT P
VARIABLE owner
Init == owner = "none" /\ TLCSet(1, "none")
Next == owner = "none" /\ owner' \in P /\ TLCSet(1, owner')
Inv == owner = "none" \/ TLCGet(1) = owner
Sym == Permutations(P)
====
