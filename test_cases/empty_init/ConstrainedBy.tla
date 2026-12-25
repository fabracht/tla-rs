---- MODULE ConstrainedBy ----
EXTENDS Integers, Sequences, TLC
CONSTANTS N, Limit
Above == N > Limit
Started == TLCGet("level") > Limit - 5
Sum == N + Limit
Some(F(_)) == SelectSeq(<<1, 2>>, F) # <<>>
Holds(F(_)) == F(Limit)
====
