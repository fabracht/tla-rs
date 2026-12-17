---- MODULE UYDef ----
EXTENDS Naturals
VARIABLES y, z
vars == <<y, z>>
inner == <<y>>
nested == <<inner, <<z>>>>
via == vars
rec == [a |-> y, b |-> z]
Idle == UNCHANGED vars
IdleNested == UNCHANGED nested
IdleVia == UNCHANGED via
IdleRec == UNCHANGED rec
====
