---- MODULE TruncatedInInit ----
EXTENDS Integers
VARIABLE s

Above == {n \in Nat : n > 5}

Init == s = Above
Next == UNCHANGED s
Inv == s = {} \/ 1000 \in s
====
