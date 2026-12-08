---- MODULE parenthesized_forms ----
EXTENDS Naturals
VARIABLES x, y

Init == x = 0 /\ y = 0

Step == x < 2 /\ x' = x + 1 /\ UNCHANGED (y)

Done == x = 2 /\ UNCHANGED (<<x, y>>)

Next == Step \/ Done

Spec == Init /\ []([Next]_(<<x, y>>))

Bounded == x <= 2 /\ y = 0
====
