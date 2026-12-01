---- MODULE cfg_names_theorem ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
Init == x = 0
Next == x' = IF x < N THEN x + 1 ELSE x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
ASSUME APos == N > 0
THEOREM TInv == x <= N
THEOREM TLive == Spec => <>(x = N + 1)
THEOREM TSafe == Spec => [](x < 2)
THEOREM TTwo == 2
====
