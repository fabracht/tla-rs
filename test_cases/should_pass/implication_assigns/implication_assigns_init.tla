---- MODULE implication_assigns_init ----
EXTENDS Sequences
VARIABLES x, y
Init == x \in {1, 2} /\ (x = 1 => y = "a") /\ (x = 2 => y = <<>>)
Next == UNCHANGED <<x, y>>
====
