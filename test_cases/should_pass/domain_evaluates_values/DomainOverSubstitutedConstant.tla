---- MODULE DomainOverSubstitutedConstant ----
EXTENDS Naturals
CONSTANT S
VARIABLE x
Pos == {n \in Nat : n > 0}
f[i \in S] == 1 \div 0
Init == x = 0
Next == x' = 1 - x
Inv == 1 \in DOMAIN f
====
