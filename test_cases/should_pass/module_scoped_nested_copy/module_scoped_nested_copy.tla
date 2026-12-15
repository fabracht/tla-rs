---- MODULE module_scoped_nested_copy ----
EXTENDS Naturals
VARIABLES a, b, c, d, e
Def == 10..11
IO == INSTANCE MSNCOuter
IM == INSTANCE MSNCMiddle WITH J <- 2
II == INSTANCE MSNCInner WITH K <- 3
Init == a \in IO!UseOuter /\ b \in IO!Op /\ c \in IM!Op /\ d \in IM!UseMiddle /\ e \in II!Op
Next == UNCHANGED <<a, b, c, d, e>>
====
