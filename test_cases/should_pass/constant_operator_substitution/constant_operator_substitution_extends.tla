---- MODULE constant_operator_substitution_extends ----
EXTENDS COBase
MCStep(old, new) == new = old + 1 \/ new = old + 2
====
