Some prose before the module, with a stray ---- and MODULE word.
---- MODULE module_preamble ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
InvOk == x = 0
====
