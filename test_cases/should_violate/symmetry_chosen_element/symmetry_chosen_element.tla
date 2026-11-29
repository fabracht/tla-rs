---- MODULE symmetry_chosen_element ----
EXTENDS TLC
CONSTANTS Proc
VARIABLES x, done
Leader == CHOOSE p \in Proc : TRUE
Init == x \in Proc /\ done = FALSE
Finish == x = Leader /\ ~done /\ done' = TRUE /\ UNCHANGED x
Next == Finish \/ UNCHANGED <<x, done>>
Spec == Init /\ [][Next]_<<x, done>> /\ WF_<<x, done>>(Finish)
Perms == Permutations(Proc)
Prop == <>done
====
