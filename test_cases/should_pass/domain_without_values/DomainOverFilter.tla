---- MODULE DomainOverFilter ----
EXTENDS Integers
VARIABLE x
Positive == {m \in Nat : m > 0}
fd[n \in Positive] == <<1>>[x + 5]
Init == x = 0
Next == x' = 1 - x
Inv == /\ 1 \in DOMAIN [n \in {m \in Nat : m > 0} |-> <<1>>[x + 5]]
       /\ -1 \in DOMAIN [n \in {m \in Int : m < 0} |-> <<1>>[x + 5]]
       /\ 1 \in DOMAIN fd
====
