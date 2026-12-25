---- MODULE ConstrainedBy ----
EXTENDS Integers, TLC
CONSTANTS N, Limit
Above == N > Limit
Early == TLCGet("level") < Limit - 4
====
