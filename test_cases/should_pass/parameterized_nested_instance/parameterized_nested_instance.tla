---- MODULE parameterized_nested_instance ----
EXTENDS Naturals
VARIABLE v
P(k) == INSTANCE PNTop WITH e <- k
N == INSTANCE PNTop WITH e <- 5
L(k) == INSTANCE PLet WITH e <- k
LS == INSTANCE PLet WITH e <- 4
Init == v = 0
Next == v' = 1 - v
Static == N!GetJ = 55 /\ N!J!Get = 55 /\ N!GetJK = 111 /\ N!J!K!Get = 111 /\ N!GetJGetK = 111
Param == P(1)!GetJ = 11 /\ P(1)!J!Get = 11 /\ P(2)!GetJ = 22
Deep == P(1)!GetJK = 23 /\ P(1)!J!K!Get = 23 /\ P(1)!GetJGetK = 23 /\ P(1)!J!GetK = 23
StateArg == P(v)!GetJ = 11 * v /\ P(v + 1)!J!K!Get = 22 * (v + 1) + 1
Unnamed == P(3)!Get = 103 /\ N!Get = 105
ParamNested == P(1)!GetQ(2) = 3 /\ N!GetQ(2) = 7
LetInstance == L(1)!GetLet = 2 /\ L(2)!GetLetP(3) = 5 /\ LS!GetLetP(3) = 7
====
