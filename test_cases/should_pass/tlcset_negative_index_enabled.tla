---- MODULE tlcset_negative_index_enabled ----
EXTENDS Integers, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = (x + 1) % 3 /\ UNCHANGED y
A == y' = y + 1 \/ TLCSet(-1, TRUE)
B == y' = 2 \/ (y' = 1 /\ TLCSet(-1, TRUE))
InvAngle == ENABLED <<A>>_y
InvPlain == ENABLED B
====
