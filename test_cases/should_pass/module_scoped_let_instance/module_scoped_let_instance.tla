---- MODULE module_scoped_let_instance ----
EXTENDS Naturals
VARIABLES a, b, c, d, e
Def == 10..11
Tenfold(v) == 10 * v
IH == INSTANCE MSLHolder
Init ==
    /\ a \in (LET L == INSTANCE MSLInner WITH K <- 1 IN L!Op)
    /\ b \in (LET L == INSTANCE MSLInner WITH K <- 1 IN L!UseInner)
    /\ c \in IH!UseLet
    /\ d \in IH!UseLetInner
    /\ e = (LET L == INSTANCE MSLInner WITH K <- 1 IN L!Ap(2))
Next == UNCHANGED <<a, b, c, d, e>>
ApReplaced == e = 20
====
