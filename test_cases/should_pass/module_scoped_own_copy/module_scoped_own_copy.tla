---- MODULE module_scoped_own_copy ----
EXTENDS Naturals
VARIABLES v
Def == 10..11
Def2 == 20..21
IH == INSTANCE MSOHolder WITH J <- 1
IC == INSTANCE MSOInner WITH K <- 1
Init == v = <<<<IH!Op, IH!UseHolder, IH!UseInner, IH!Num, IH!UseHolderNum, IH!UseNum>>, <<IC!Op, IC!UseInner, IC!Num, IC!UseNum>>>>
Next == UNCHANGED v
AsTLC == v = <<<<20..21, 20..21, 10..11, 99, 99, 98>>, <<10..11, 10..11, 98, 98>>>>
====
