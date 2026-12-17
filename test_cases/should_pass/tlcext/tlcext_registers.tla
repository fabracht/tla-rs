---- MODULE tlcext_registers ----
EXTENDS Naturals, TLC, TLCExt
VARIABLES x, c, d
Init == /\ x = 0
        /\ c = TLCGetOrDefault(1, 7)
        /\ TLCSet(2, 40)
        /\ TLCSet("s:k", 2)
        /\ d = TLCGetOrDefault(2, 0) + TLCGetOrDefault("s:k", 0) + TLCGetOrDefault("distinct", 0)
Next == /\ x < 3
        /\ \E step \in {1, 2} : x' = x + step
        /\ c' = TLCGetAndSet(1, +, 1, 0) % 3
        /\ TLCDefer(TLCSet(2, 0))
        /\ d' = TLCGetOrDefault(2, 0)
Registers == d = 42 \/ d = 40
====
