---- MODULE FairnessFormula ----
EXTENDS Naturals
CONSTANT C
VARIABLES x, t
v == <<x, t>>
Init == x = 0 /\ t = 0
Toggle == t' = 1 - t /\ x' = x
Go == t = 1 /\ x = 0 /\ x' = 1 /\ t' = t
Never == x = 5 /\ x' = 6 /\ t' = t
Step(p) == IF p = 1 THEN Go ELSE Never
Next == Toggle \/ Go \/ Never
Fair(u) == WF_u(Toggle) /\ SF_u(Go)
Inner(u, p) == SF_u(Step(p))
Outer(u, p) == WF_u(Toggle) /\ Inner(u, p)
Strong(A) == SF_v(A)
AllFair(S) == \A p \in S : SF_v(Step(p))
RECURSIVE Rec(_)
Rec(k) == IF k = 0 THEN SF_v(Go) ELSE Rec(k - 1)
RECURSIVE RecAll(_)
RecAll(k) == IF k = 0 THEN WF_v(Toggle) ELSE SF_v(Step(k)) /\ RecAll(k - 1)
RECURSIVE Both(_)
Both(k) == IF k = 0 THEN SF_v(Go) ELSE Both(k - 1) /\ Both(k - 1)
Drive(p) == IF p = 1 THEN Toggle ELSE Never
I == INSTANCE FairnessFormulaModule WITH K <- 1
J(K) == INSTANCE FairnessFormulaModule
M == INSTANCE FairnessFormulaMapped WITH b <- (t = 1 /\ x = 0), n <- x
OrNever == Init /\ [][Next]_v /\ WF_v(Toggle) /\ (SF_v(Go) \/ SF_v(Never))
OrInfinitely == Init /\ [][Next]_v /\ WF_v(Toggle) /\ (SF_v(Go) \/ []<>(t = 1))
ForallOr == Init /\ [][Next]_v /\ WF_v(Toggle) /\ \A p \in {1, 2} : SF_v(Step(p)) \/ WF_v(Never)
OrSame == Init /\ [][Next]_v /\ WF_v(Toggle) /\ (SF_v(Go) \/ SF_v(Step(1)))
ExistsStep == Init /\ [][Next]_v /\ WF_v(Toggle) /\ \E p \in {1} : SF_v(Step(p))
Implication == Init /\ [][Next]_v /\ WF_v(Toggle) /\ ([]<>(t = 1) => SF_v(Go))
Negation == Init /\ [][Next]_v /\ WF_v(Toggle) /\ ~SF_v(Go)
Operator == Init /\ [][Next]_v /\ Fair(v)
Nested == Init /\ [][Next]_v /\ Outer(v, 1)
ActionArgument == Init /\ [][Next]_v /\ WF_v(Toggle) /\ Strong(Go)
OperatorSet == Init /\ [][Next]_v /\ WF_v(Toggle) /\ AllFair({1, 2})
LetName == Init /\ [][Next]_v /\ LET G == SF_v(Go) IN G /\ WF_v(Toggle)
LetOperator == Init /\ [][Next]_v /\ LET G(a) == SF_v(a) IN G(Go) /\ WF_v(Toggle)
Recursive == Init /\ [][Next]_v /\ WF_v(Toggle) /\ Rec(2)
RecursiveAll == Init /\ [][Next]_v /\ WF_v(Toggle) /\ RecAll(2)
ConstantIf == Init /\ [][Next]_v /\ WF_v(Toggle) /\ IF C THEN SF_v(Go) ELSE WF_v(Never)
Instance == Init /\ [][Next]_v /\ I!Fair(v)
ParameterizedInstance == Init /\ [][Next]_v /\ J(1)!Fair(v)
MappedInstance == Init /\ [][Next]_v /\ WF_v(Toggle) /\ M!Fair
BoxedForall == Init /\ [][Next]_v /\ SF_v(Go) /\ [](\A p \in {1} : WF_v(Drive(p)))
BoxedForallNever == Init /\ [][Next]_v /\ SF_v(Go) /\ [](\A p \in {2} : WF_v(Drive(p)))
RecursiveBoth == Init /\ [][Next]_v /\ WF_v(Toggle) /\ Both(3)
Reach == <>(x = 1)
====
