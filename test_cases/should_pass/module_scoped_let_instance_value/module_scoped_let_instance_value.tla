---- MODULE module_scoped_let_instance_value ----
EXTENDS Naturals
VARIABLES a, b, c, d, e, f
Q(k) == INSTANCE MSLInner WITH K <- k
IH == INSTANCE MSLHolder
Init ==
    /\ a \in (LET L == INSTANCE MSLInner WITH K <- 1 IN L!Op)
    /\ b \in (LET L == INSTANCE MSLInner WITH K <- 1 IN L!UseInner)
    /\ c \in IH!UseLet
    /\ d \in IH!UseLetInner
    /\ e \in Q(2)!UseInner
    /\ f = (LET L == INSTANCE MSLInner WITH K <- 1 IN L!Lim)
Next == UNCHANGED <<a, b, c, d, e, f>>
LimReplaced == f = 40
====
