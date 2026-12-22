---- MODULE EveryPlace ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES a, h
B == {n \in Nat : n > 5}
Init == a = 1000 /\ h = <<>>
G(s) == a \in s
Step == a \in B \cup {1} /\ a' = 1001 - a /\ h' = SelectSeq(<<a>>, LAMBDA e : e \in B \cup {0})
Step2 == G(B \cup {0}) /\ a' = a - 1 /\ a > 997 /\ h' = h
Con == a \in B \cup {0,1}
ActC == a' \in B \cup {0,1}
VW == <<a, a \in B \cup {0}>>
Next == Step \/ Step2
Live == []<>(a \in B \cup {0}) 
L2 == [](<><<Step>>_a)
Sp == Init /\ [][Next]_<<a,h>> /\ WF_<<a,h>>(Step) 
T == ENABLED Step /\ (a \in B => ENABLED (a \in B \cup {0} /\ a' = 5))
P3 == [][(a \in B \cup {1})]_a
====
