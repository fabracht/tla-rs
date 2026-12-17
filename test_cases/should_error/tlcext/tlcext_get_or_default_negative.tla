---- MODULE tlcext_get_or_default_negative ----
EXTENDS Integers, TLCExt
VARIABLE x
Init == x = TLCGetOrDefault(-1, 5)
Next == UNCHANGED x
====
