---- MODULE FairnessFormulaMapped ----
EXTENDS Naturals
VARIABLES b, n
MGo == b /\ n = 0 /\ n' = 1 /\ b' = FALSE
Fair == SF_<<b, n>>(MGo)
====
