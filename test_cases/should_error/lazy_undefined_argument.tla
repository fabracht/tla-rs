---- MODULE lazy_undefined_argument ----
EXTENDS Integers
VARIABLE x
Second(a, b) == b
Init == x = 0
Next == UNCHANGED x
InvUndefined == Second(Undefinedd + 1, TRUE)
====
