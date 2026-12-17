---- MODULE tlcext_model_value ----
EXTENDS Naturals, Sequences, TLC, TLCExt
CONSTANT a
VARIABLE p
Procs == {TLCModelValue("p" \o ToString(i)) : i \in 1..3}
Init == p \in Procs
Next == p' \in Procs \ {p}
ModelValues == /\ TLCModelValue("a") = a
               /\ TLCModelValue("p1") \in Procs
               /\ TLCModelValue("p1") # 1
               /\ ToString(p) \in {"p1", "p2", "p3"}
====
