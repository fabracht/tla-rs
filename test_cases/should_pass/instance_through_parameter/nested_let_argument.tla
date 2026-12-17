---- MODULE nested_let_argument ----
EXTENDS Naturals
VARIABLES x, y
P(v) == INSTANCE M1 WITH s <- v
Next == LET c == x IN LET d == c IN P(d)!Step /\ UNCHANGED y
Inv == x <= 3 /\ y <= 3
Init == x = 0 /\ y = 0
====
