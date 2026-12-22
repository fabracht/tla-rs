---- MODULE trailing_comment_before_header ----
EXTENDS Naturals, A, C
VARIABLE x
Init == x = 0
Next == x < V + U /\ x' = x + 1
Spec == Init /\ [][Next]_x
Inv == x <= 9
====
(* c
 *) ---- MODULE A ----
V == 2
====
(* c *) ---- MODULE C ----
U == 0
====
