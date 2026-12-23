---- MODULE joined ----
EXTENDS Naturals
VARIABLE votes, n
Init == votes = [r |-> {}, s |-> {}] /\ n = 0
Add == votes' = [votes EXCEPT !.r = @ \cup {"a"}] /\ n' = n
Rem == n < 3 /\ votes' = [votes EXCEPT !.r = @ \ {"a"}] /\ n' = n + 1
Put == votes' = [votes EXCEPT !.r = {"b"}] /\ n' = n
Next == Add \/ Rem \/ Put
====
