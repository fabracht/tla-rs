---- MODULE unchanged_builtin_call ----
EXTENDS Naturals, Sequences
VARIABLES q
Init == q = <<>>
Next == \/ Len(q) < 2 /\ q' = Append(q, 1)
        \/ Len(q) = 2 /\ q' = <<2, 2>> /\ UNCHANGED Len(q)
        \/ Len(q) = 2 /\ q' = <<>> /\ UNCHANGED Len(q)
====
