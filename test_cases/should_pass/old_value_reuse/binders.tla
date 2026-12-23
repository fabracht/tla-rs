---- MODULE binders ----
EXTENDS Naturals, Sequences
VARIABLE f
Apply(F(_), S) == {F(e) : e \in S}
Init == f = [k \in 1..4 |-> 0]
InLambda == f[1] < 2 /\ f' = [f EXCEPT ![1] =
    CHOOSE y \in Apply(LAMBDA e : e + @, {1}) : TRUE]
InLetOperator == f[2] < 2 /\ f' = [f EXCEPT ![2] =
    LET Plus(e) == {y \in 0..9 : y = e + @} IN CHOOSE y \in Plus(1) : TRUE]
InLetFunction == f[3] < 2 /\ f' = [f EXCEPT ![3] =
    LET next[e \in 0..2] == {y \in 0..9 : y = e + @}
    IN  CHOOSE y \in next[1] : TRUE]
InConstructor == f[4] < 2 /\ f' = [f EXCEPT ![4] =
    [e \in 0..2 |-> CHOOSE y \in 0..9 : y = e + @][1]]
Next == InLambda \/ InLetOperator \/ InLetFunction \/ InConstructor
====
