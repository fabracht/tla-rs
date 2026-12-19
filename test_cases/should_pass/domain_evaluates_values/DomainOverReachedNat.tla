---- MODULE DomainOverReachedNat ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE DomainNatModule WITH K <- 1
fi[i \in IF TRUE THEN Nat ELSE {}] == 1 \div 0
fc[i \in CHOOSE S \in {Nat} : TRUE] == 1 \div 0
fk[i \in CASE TRUE -> Nat [] OTHER -> {}] == 1 \div 0
fm[i \in I!S] == 1 \div 0
Init == x = 0
Next == x' = 1 - x
Inv == /\ DOMAIN fi = Nat
       /\ DOMAIN fc = Nat
       /\ 0 \in DOMAIN fk
       /\ DOMAIN fm = Nat
       /\ 0 \in DOMAIN [i \in IF x >= 0 THEN Nat ELSE {} |-> 1 \div 0]
====
