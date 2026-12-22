---- MODULE Messages ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES q
Init == q = <<>>
Next == Len(q) < 3 /\ \E m \in {[t |-> 1000, k |-> {5}]} : q' = Append(q, m)
Msg == [t : Nat, k : SUBSET Nat] \cup [t : {n \in Int : n < 0}, k : SUBSET Int]
T == q \in Seq(Msg) /\ \A i \in DOMAIN q : q[i] \in Msg /\ q[i].t \in Nat
====
