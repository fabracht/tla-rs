---- MODULE trailing_chain ----
EXTENDS Naturals
VARIABLE x
M == INSTANCE Mid WITH z <- x
Spec == x = 0 /\ [][x < M!Cap /\ x' = x + 1]_x
Inv == M!Ok
====
---- MODULE Low ----
EXTENDS Naturals
Cap == 2
====
---- MODULE Mid ----
EXTENDS Low
VARIABLE z
F == INSTANCE TrailingChainFile
Ok == z <= Cap /\ F!Two = 2
====
