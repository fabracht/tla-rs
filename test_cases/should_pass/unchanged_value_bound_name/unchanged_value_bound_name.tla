---- MODULE unchanged_value_bound_name ----
EXTENDS Naturals
VARIABLES s, t
I == INSTANCE UnchangedValueBoundNameKeep
Keep(v) == UNCHANGED v
Apply(Op(_), v) == Op(v)
Apply2(Op(_), v) == Apply(Op, v)
ApplyLet(Op(_), v) == LET w == v IN Op(w)
Init == s = 0 /\ t = 0
Step == t' = t + 1 /\ s' = s
B1 == Step /\ Apply(Keep, t)
B2 == Step /\ Apply(LAMBDA v : UNCHANGED v, t)
B3 == Step /\ Apply2(Keep, t)
B4 == Step /\ ApplyLet(Keep, t)
B5 == Step /\ LET K(q) == UNCHANGED q IN LET w == t IN K(w)
B6 == Step /\ Apply(I!Keep, t)
B7 == Step /\ LET w == t IN I!Keep(w)
Next == B1 \/ B2 \/ B3 \/ B4 \/ B5 \/ B6 \/ B7
Inv == t = 0
====
