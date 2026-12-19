---- MODULE EnabledExtendedDefinition ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
INSTANCE MidExtEn WITH q <- 0, r <- 0
Inv == XEn /\ ~XEnF
====
