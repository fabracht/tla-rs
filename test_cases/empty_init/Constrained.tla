---- MODULE Constrained ----
EXTENDS Integers, TLC
CONSTANT N
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
False == N > 5
True == N < 5
AtStart == TLCGet("level") < 1
Number == N
Reading == x > 5
M(K) == INSTANCE ConstrainedBy WITH Limit <- K
Instanced == M(5)!Above
InstancedTrue == M(1)!Above
InstancedReading == M(x)!Above
InstancedLevel == M(5)!Early
CONSTANT Level
Current == TLCGet("level")
AtLevel == Level >= 1 /\ Level < 3
OverNat == \E n \in Nat : n > 200
SmallNat == \E n \in Nat : n > 3
InstancedTwice == M(M(TLCGet("level"))!Sum)!Sum >= 7
Reached(n) == n <= TLCGet("level")
S == INSTANCE ConstrainedBy WITH Limit <- 1
Selecting == S!Some(Reached)
Large(n) == n > 5
Printing == ~PrintT("printed")
InstancedOperator == M(5)!Holds(Large)
====
