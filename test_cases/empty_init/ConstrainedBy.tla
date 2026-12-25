---- MODULE ConstrainedBy ----
EXTENDS Integers, Sequences, TLC
CONSTANTS N, Limit
Above == N > Limit
Early == TLCGet("level") < Limit - 4
Sum == N + Limit
Some(F(_)) == SelectSeq(<<1, 2>>, F) # <<>>
Holds(F(_)) == F(Limit)
====
