---- MODULE Constants ----
EXTENDS Naturals
CONSTANTS C, D, E, F, G, H, I, J, K, L, M
False == FALSE
NamesFalse == False
Both == TRUE /\ False
Twice == C /\ C
Mutual == C /\ D /\ E /\ F /\ G /\ H /\ I /\ J /\ K /\ L /\ M
Exceeds == 1 > 5
Next == TRUE
Spec == C /\ [][Next]_<<>>
====
