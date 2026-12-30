---- MODULE Constrained ----
EXTENDS Integers, FiniteSets, Sequences, TLC
CONSTANT N
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
False == N > 5
True == N < 5
Started == TLCGet("level") > 0
Number == N
Reading == x > 5
M(K) == INSTANCE ConstrainedBy WITH Limit <- K
Instanced == M(5)!Above
InstancedTrue == M(1)!Above
InstancedReading == M(x)!Above
InstancedLevel == M(5)!Started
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
NoState == x = 0 /\ x > 0
OneState == x = 5
Subsets == \E s \in SUBSET {1, 2} : N \in s
RECURSIVE Up(_)
Up(n) == Up(n + 1)
Endless == Up(0)
EndlessByName == SelectSeq(<<1>>, Up) = <<>>
Range == Cardinality((1..100000000) \ {5}) = 3
CONSTANT Unending
EveryUp == {n \in Nat : Up(n)}
InUnending == N \in Unending
UnendingLarge == Unending > 5
LevelLarge == Level > 5
Labeled == large :: N > 5
Negative == x < 0
CONSTANT Shown
Announced == IF PrintT("announced") THEN 3 ELSE 4
Fewer == Shown > 5
====
