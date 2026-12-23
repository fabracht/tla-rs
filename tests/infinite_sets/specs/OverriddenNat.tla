---- MODULE OverriddenNat ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES a
NatO == 0..3
Init == a \in Nat
Next == a' \in {n \in Nat : n # a}
TypeOK == a \in Nat /\ Nat = 0..3 /\ Cardinality(Nat)=4 /\ {n \in Nat : n > 1} = {2,3} /\ <<{n \in Nat : n > 1}>>[1] = 2..3 /\ [{1}->Nat] = [{1}->0..3] /\ IsFiniteSet(Nat) 
====
