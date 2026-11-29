---- MODULE let_in_branch_junction ----
EXTENDS Naturals
VARIABLES s, n
Init == s = <<0, 0>> /\ n = 0
Next == IF n = 0
        THEN /\ s' = LET k == 1 IN [s EXCEPT ![1] = @ + k]
             /\ n' = n + 1
        ELSE IF n = 1
             THEN /\ n' = LET k == 1 IN n + k
                  /\ s' = LET j == 2 IN <<j, j>>
             ELSE UNCHANGED <<s, n>>
InvState == \/ n = 0 /\ s = <<0, 0>>
            \/ n = 1 /\ s = <<1, 0>>
            \/ n = 2 /\ s = <<2, 2>>
====
