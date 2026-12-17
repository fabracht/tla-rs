---- MODULE PrimedLetMapped ----
EXTENDS Naturals
VARIABLE y
MInit == y \in [{1, 2} -> Nat]
MNext == y' = [i \in DOMAIN y |-> y[i] + 1]
MSpec == MInit /\ [][MNext]_y
====
