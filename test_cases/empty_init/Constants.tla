---- MODULE Constants ----
EXTENDS Naturals
CONSTANT C
False == FALSE
NamesFalse == False
Both == TRUE /\ False
Twice == C /\ C
Exceeds == 1 > 5
Next == TRUE
Spec == C /\ [][Next]_<<>>
====
