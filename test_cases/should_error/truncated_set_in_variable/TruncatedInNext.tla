---- MODULE TruncatedInNext ----
EXTENDS Integers
VARIABLE s

Above == {n \in Nat : n > 5}

Init == s = {}
Next == s = {} /\ s' = Above
Inv == s = {} \/ 1000 \in s
====
