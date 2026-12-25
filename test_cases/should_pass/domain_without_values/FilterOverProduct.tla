---- MODULE FilterOverProduct ----
EXTENDS Integers, FiniteSets
VARIABLE x
F[i \in 0..2, j \in 0..2] == IF i = 0 \/ j = 0 THEN 0 ELSE 1 + F[i - 1, j - 1]
Pairs == (0..2) \X (0..2)
Init == x = 0
Next == x' = 1 - x
Inv == /\ <<2, 1>> \in {p \in DOMAIN F : 4 \div p[2] > 1}
       /\ <<2, 1>> \in {p \in Pairs : 4 \div p[2] > 1}
       /\ <<2, 1>> \in {p \in (0..2) \X (0..2) : 4 \div p[2] > 1}
====
