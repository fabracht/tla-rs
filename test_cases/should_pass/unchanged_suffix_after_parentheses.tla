---- MODULE unchanged_suffix_after_parentheses ----
EXTENDS Naturals
VARIABLES x, y, f
Init == x = 0 /\ y = 0 /\ f = <<0, 0>>
Next == /\ x < 2
        /\ x' = x + 1
        /\ f' = f
        /\ y' = y
        /\ UNCHANGED (f)[1]
        /\ UNCHANGED <<y, f>>[1]
====
