---- MODULE nested ----
EXTENDS Naturals
VARIABLES g, h
Low(p) == IF p[1] <= p[2] THEN 1 ELSE 2
Init == /\ g = [i \in 1..2 |-> [j \in 1..2 |-> 0]]
        /\ h = {}
InnerValue == \E i, j \in 1..2 :
    /\ g[i][j] < 2
    /\ g' = [g EXCEPT ![i] = [@ EXCEPT ![j] = CHOOSE y \in 0..9 : y = @ + 1]]
    /\ h' = {}
OuterKey == \E i \in 1..2 :
    /\ g[i][1] + g[i][2] < 4
    /\ g' = [g EXCEPT ![i] = [@ EXCEPT ![CHOOSE k \in 1..2 : k = Low(@)] = 2]]
    /\ h' = {}
Both == \E i \in 1..2 :
    /\ g[i][1] < 2
    /\ g' = [g EXCEPT ![i] =
               CHOOSE p \in {[@ EXCEPT ![1] = CHOOSE y \in 0..9 : y = @ + 1]} : TRUE]
    /\ h' = [g EXCEPT ![i] =
               {[@ EXCEPT ![1] = CHOOSE y \in 0..9 : y = @ + 2],
                [@ EXCEPT ![2] = CHOOSE y \in 0..9 : y = @ + 3]}][i]
Next == InnerValue \/ OuterKey \/ Both
====
