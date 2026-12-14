---- MODULE unchanged_bound_name ----
EXTENDS Naturals
VARIABLES a, b, c, d, e, f, g
vars == <<a, b, c, d, e, f, g>>
K == INSTANCE UnchangedBoundNameKeep
Keep(v) == UNCHANGED v
Hold(v, n) == \E p \in {n} : UNCHANGED <<p, v>>
Init == a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ e = 0 /\ f = 0 /\ g = 0
A == \E p \in {1} : a = 0 /\ a' = 1 /\ UNCHANGED p /\ UNCHANGED <<b, c, d, e, f, g>>
B == \E p \in {1, 2} : b = 0 /\ b' = p /\ UNCHANGED <<p, a, c, d, e, f, g>>
C == LET k == 2
         w == <<a, b>>
     IN c = 0 /\ c' = 1 /\ UNCHANGED k /\ UNCHANGED <<w, d, e, f, g>>
D == \E p \in {1} : LET q == p IN d = 0 /\ d' = 1 /\ Keep(p) /\ Keep(q) /\ Keep(<<a, b, c, e, f, g>>)
E == e = 0 /\ e' = 1 /\ Hold(a, 1) /\ Keep(b) /\ UNCHANGED <<c, d, f, g>>
F == \E p \in {1} : f = 0 /\ f' = 1 /\ K!Keep(p) /\ K!Keep(<<a, b, c, d, e, g>>)
G == \E p \in {1} : g = 0 /\ g' = 1 /\ (\E r \in {p} : UNCHANGED <<r, p>>) /\ UNCHANGED <<a, b, c, d, e, f>>
Next == A \/ B \/ C \/ D \/ E \/ F \/ G
Inv == a <= 1 /\ b <= 2
====
