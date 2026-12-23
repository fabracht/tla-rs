---- MODULE NestedConstants ----
EXTENDS Naturals
VARIABLE x
Base == 3
---- MODULE Low ----
CONSTANT N
VARIABLE y
Top == N + 1
Set == {i \in 1..Top : i > 1}
Table[i \in 1..Top] == i * N
Pairs == {<<a, b>> \in Set \X Set : a < b}
Has == y \in Set
Can == ENABLED (y' \in Set /\ y' > N)
====
---- MODULE High ----
Top == 5
Set == {i \in 1..Top : i > 1}
Table[i \in 1..Top] == i * 10
Evens == {i \in 1..Base : i % 2 = 1}
====
---- MODULE Bound ----
CONSTANT Top
Set == {i \in 1..Top : i > 1}
====
Evens == {i \in 1..Base : i % 2 = 0}
A == INSTANCE Low WITH N <- 1, y <- x
B == INSTANCE Low WITH N <- 2, y <- x
H == INSTANCE High
P(n) == INSTANCE Bound WITH Top <- n
Init == x = 0
Next == x' = (x + 1) % 5
Statics == /\ A!Set = {2} /\ B!Set = {2, 3} /\ H!Set = {2, 3, 4, 5}
           /\ A!Table[2] = 2 /\ B!Table[2] = 4 /\ H!Table[2] = 20
           /\ A!Pairs = {} /\ B!Pairs = {<<2, 3>>}
           /\ Evens = {2}
Lets == /\ (LET L == INSTANCE Bound WITH Top <- 3 IN L!Set) = {2, 3}
        /\ (LET L == INSTANCE Bound WITH Top <- 4 IN L!Set) = {2, 3, 4}
        /\ (LET L == INSTANCE Bound WITH Top <- x IN L!Set) = 2..x
        /\ \A n \in 1..4 : (LET L == INSTANCE Bound WITH Top <- n IN L!Set) = 2..n
Params == \A n \in 0..4 : P(n)!Set = 2..n /\ P(x)!Set = 2..x
States == (A!Has <=> x = 2) /\ (B!Has <=> x \in {2, 3}) /\ A!Can /\ B!Can
Inv == Statics /\ Lets /\ Params /\ States
====
