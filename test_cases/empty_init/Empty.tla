---- MODULE Empty ----
EXTENDS Integers, TLC
CONSTANT N
VARIABLE x
NoMember == x \in {}
Contradiction == x = 0 /\ x > 1
FalseGuard == N > 5 /\ x = 0
ConstantFalse == N > 5
PastTheBound == x \in Nat /\ x > 1000
Next == x < 2 /\ x' = x + 1
Within == x > 5
Reached == <>(x = 2)
StartsAtFive == x = 5
Spec == NoMember /\ [][Next]_x
Trivial == NoMember /\ ConstantFalse /\ [][Next]_x
Nested == (NoMember /\ ConstantFalse) /\ [][Next]_x
NestedRight == NoMember /\ (ConstantFalse /\ [][Next]_x)
Listed == /\ NoMember /\ (TRUE /\ ConstantFalse)
          /\ [][Next]_x
OtherModule == INSTANCE Conjunct WITH Limit <- N
OfInstance == NoMember /\ OtherModule!Exceeded /\ [][Next]_x
BeforeFairness == NoMember /\ ConstantFalse /\ [][Next]_x /\ \A i \in 1..N : WF_x(Next)
InsideInit == x = 0 /\ 1 > N /\ ConstantFalse
FalseInsideInit == InsideInit /\ [][Next]_x /\ \A i \in 1..N : WF_x(Next)
Holds == TRUE
AlsoFalse == FALSE
Replaced == NoMember /\ Holds /\ [][Next]_x
ByLevel == TLCGet("level") = 9
Running == StartsAtFive /\ ByLevel /\ [][Next]_x
OneState == TLCGet("distinct") = 1
NoState == TLCGet("distinct") = 0
====
