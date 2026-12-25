---- MODULE FilterReadingDomain ----
EXTENDS Integers, FiniteSets
VARIABLE x
W[i \in 0..2] == IF i = 0 THEN 1 \div 0 ELSE W[i - 1]
P[i \in 0..1, j \in 0..1] == IF i = 0 THEN 1 \div 0 ELSE P[i - 1, j]
V[j \in DOMAIN W] == IF j = 0 THEN 0 ELSE V[j - 1]
IsLast(s) == \A k \in DOMAIN W : k <= s
Init == x = 0
Next == x' = 1 - x /\ x' \in {s \in DOMAIN W : s \in DOMAIN W}
Inv == /\ 1 \in {s \in DOMAIN W : s \in DOMAIN W}
       /\ 2 \in {s \in DOMAIN W : IsLast(s)}
       /\ 1 \in {s \in DOMAIN W : s \in DOMAIN V}
       /\ <<0, 1>> \in {s \in DOMAIN P : <<s[2], s[1]>> \in DOMAIN P}
====
