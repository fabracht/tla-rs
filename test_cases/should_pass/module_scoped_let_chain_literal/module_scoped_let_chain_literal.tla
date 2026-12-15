---- MODULE module_scoped_let_chain_literal ----
EXTENDS Naturals
VARIABLES v
DefBase == 10..11
DefMid == 30..31
I == INSTANCE MSLCMid WITH M <- 1
Init == v = <<<<I!Op, I!UseMid, I!UseHead, I!UseBase, I!Num, I!UseMidNum, I!UseHeadNum, I!UseNum>>,
              LET L == INSTANCE MSLCMid WITH M <- 1 IN <<L!Op, L!UseMid, L!UseHead, L!UseBase, L!Num, L!UseMidNum, L!UseHeadNum, L!UseNum>>,
              LET L == INSTANCE MSLCHead WITH J <- 1 IN <<L!Op, L!UseHead, L!UseBase, L!Num, L!UseHeadNum, L!UseNum>>>>
Next == UNCHANGED v
AsTLC == v = <<<<30..31, 30..31, 10..11, 10..11, 99, 99, 97, 97>>,
               <<1..3, 30..31, 10..11, 10..11, 97, 99, 97, 97>>,
               <<1..3, 10..11, 10..11, 97, 97, 97>>>>
====
