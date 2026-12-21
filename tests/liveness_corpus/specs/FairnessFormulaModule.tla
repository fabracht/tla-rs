---- MODULE FairnessFormulaModule ----
EXTENDS Naturals
CONSTANT K
VARIABLES x, t
IToggle == t' = 1 - t /\ x' = x
IGo == t = 1 /\ x = 0 /\ x' = 1 /\ t' = t
INever == x = 5 /\ x' = 6 /\ t' = t
Fair(u) == WF_u(IToggle) /\ SF_u(IF K = 1 THEN IGo ELSE INever)
====
