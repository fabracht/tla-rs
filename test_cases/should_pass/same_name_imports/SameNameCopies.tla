---- MODULE SameNameCopies ----
EXTENDS CopiesBase, CopiesMiddle
INSTANCE CopiesBase
Init == u = "root"
Next == UNCHANGED u
Inv == B = "root" /\ F = "root"
====
