---- MODULE module_scoped_precedence ----
EXTENDS MSPExt
VARIABLES v
DefNum == 44
DefFirst == 10..11
DefSecond == 20..21
Init == v = <<Num, Op, UseExt>>
Next == UNCHANGED v
AsTLC == v = <<44, 20..21, <<44, 20..21>>>>
====
