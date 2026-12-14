---- MODULE unchanged_higher_order ----
EXTENDS Naturals
VARIABLES s, t
I == INSTANCE UnchangedHigherOrderKeep
Keep(v) == UNCHANGED v
Same(v) == v' = v
Apply(Op(_), v) == Op(v)
Apply2(Op(_), v) == Apply(Op, v)
ApplyLet(Op(_), v) == LET w == v IN Op(w)
Init == s = 0 /\ t = 0
Step == t' = t + 1 /\ s' = s
B1 == Step /\ Apply(Keep, t)
B2 == Step /\ Apply(Same, t)
B3 == Step /\ Apply(LAMBDA v : UNCHANGED v, t)
B4 == Step /\ Apply2(Keep, t)
B5 == Step /\ Apply2(LAMBDA v : v' = v, t)
B6 == Step /\ ApplyLet(Keep, t)
B7 == Step /\ LET K(q) == UNCHANGED q IN LET w == t IN K(w)
B8 == Step /\ \E p \in {1} : Apply(Keep, <<t, p>>)
B9 == Step /\ Apply(I!Keep, t)
B10 == Step /\ LET w == t IN I!Keep(w)
P == s < 2 /\ s' = s + 1 /\ t' = t /\ Apply(Keep, t) /\ Apply2(Same, t) /\ \E p \in {1} : Apply(Keep, p)
Next == P \/ B1 \/ B2 \/ B3 \/ B4 \/ B5 \/ B6 \/ B7 \/ B8 \/ B9 \/ B10
Inv == t = 0
====
