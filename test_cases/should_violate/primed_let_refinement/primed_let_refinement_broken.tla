---- MODULE primed_let_refinement_broken ----
EXTENDS Naturals, Sequences
VARIABLE x
MapSeq(seq, Op(_)) ==
    LET F[i \in 0..Len(seq)] == IF i = 0 THEN << >> ELSE Append(F[i - 1], Op(seq[i]))
    IN F[Len(seq)]
Lam == MapSeq(x, LAMBDA m: m + 1)
I == INSTANCE PrimedLetMappedByTwo WITH y <- Lam
ISpec == I!MSpec
Init == x = <<1, 2>>
Next == x' = [i \in DOMAIN x |-> x[i] + 1] /\ x[1] < 3
Spec == Init /\ [][Next]_x
====
