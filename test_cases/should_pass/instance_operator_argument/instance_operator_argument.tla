---- MODULE instance_operator_argument ----
EXTENDS Naturals
VARIABLE v
Inc(a) == a + 100
Add(a, b) == a + b + 10
Shift(a) == a + v
I == INSTANCE IOAHM WITH c <- 1, x <- v
K == INSTANCE IOAHM WITH c <- 5, x <- v
P(k) == INSTANCE IOAHM WITH c <- k, x <- v
U == INSTANCE IOAMid WITH c <- 4, x <- v
Apply(G(_)) == I!Twice(G, 0)
Init == v = 0
Next == v' = (v + 1) % 3
Named == I!Twice(Inc, 0) = 200
Param == P(5)!Twice(Inc, 0) = 200
Lambda == I!Twice(LAMBDA a : a + 3, 0) = 6
LetOp == LET G(a) == a + 7 IN I!Twice(G, 0) = 14
Passthrough == Apply(Inc) = 200
TwoParams == I!Fold(Add, 1, 2) = 25
OwnInc == I!Twice(I!Inc, 0) = 2
OtherInc == I!Twice(K!Inc, 0) = 10
ParamInc == P(3)!Twice(K!Inc, 0) = 10
Mixed == I!Both(Inc, 0) = 101
StateArg == I!Twice(Shift, 0) = 2 * v
ReadsVar == I!ReadX(Shift) = 2 * v
Nested == I!J!Thrice(Inc, 0) = 300
ParamNested == P(2)!J!Thrice(Inc, 1) = 301
NestedOwn == P(2)!J!Thrice(I!J!Inc, 1) = 4
Unnamed == U!Twice(Inc, 0) = 200
UnnamedOwn == U!Twice(U!Inc, 0) = 8
NoCapture == \A k \in {25} : I!BoundQ(LAMBDA a : a + k, 0)
BoundArg == \A n \in {4} : P(n)!Twice(LAMBDA a : a + n, 0) = 8
====
