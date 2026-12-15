---- MODULE module_scoped_let_extended_literal ----
EXTENDS Naturals
VARIABLES v
DefBase == 10..11
DefExt == 20..21
I == INSTANCE MSXExt WITH K <- 1
Init == v = <<<<I!Op, I!UseExt, I!UseCopy, I!Num, I!UseExtNum, I!UseCopyNum>>,
              LET L == INSTANCE MSXExt WITH K <- 1 IN <<L!Op, L!UseExt, L!UseCopy, L!Num, L!UseExtNum, L!UseCopyNum>>>>
Next == UNCHANGED v
AsTLC == v = <<<<20..21, 20..21, 20..21, 98, 98, 98>>, <<1..3, 20..21, 20..21, 98, 98, 98>>>>
====
