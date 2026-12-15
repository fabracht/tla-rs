---- MODULE module_scoped_let_held_literal ----
EXTENDS Naturals
VARIABLES v
Def == 10..11
Def2 == 20..21
Init == v = <<LET L == INSTANCE MSOHolder WITH J <- 1 IN <<L!Op, L!UseHolder, L!UseInner, L!Num, L!UseHolderNum, L!UseNum, L!Str>>,
              LET L == INSTANCE MSOInner WITH K <- 1 IN <<L!Op, L!UseInner, L!Num, L!UseNum, L!Str>>>>
Next == UNCHANGED v
AsTLC == v = <<<<1..3, 20..21, 10..11, 98, 99, 98, "s">>, <<1..3, 10..11, 98, 98, "s">>>>
====
