---- MODULE FunAbs ----
EXTENDS Naturals
VARIABLE f
En == ENABLED (f' = [f EXCEPT ![1] = 5])
En2 == ENABLED (f[1] = 9 /\ f' = f)
====
