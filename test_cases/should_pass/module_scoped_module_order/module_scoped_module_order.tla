---- MODULE module_scoped_module_order ----
EXTENDS Naturals, MSMFirst, MSMSecond
VARIABLES v
DefFirst == 10..11
DefSecond == 20..21
Init == v = <<Num, UseFirst, UseSecond, Op>>
Next == UNCHANGED v
AsTLC == v = <<2, 2, 2, 20..21>>
====
