---- MODULE Ends ----
EXTENDS Integers, TLC

VARIABLE x

Zero == x = 0
Repeated == \E a, b \in 0..1 : x = a + b
OneOrTwo == x \in {1, 2}
Stay == x' = x
OnceFromOne == x = 1 /\ x' = 3
Positive == x > 0

SumsCounted == LET stats == TLCGet("stats") IN stats.initial = 4 /\ stats.generated = 7 /\ stats.distinct = 3
TwoInitial == TLCGet("stats").initial = 2 /\ TLCGet("distinct") = 3
OneLevel == TLCGet("diameter") = 1
TwoLevels == TLCGet("diameter") = 2
OneGenerated == TLCGet("generated") = 1 /\ TLCGet("stats").initial = 1
Text == "a"

ASSUME TLCGet("distinct") = 0 /\ TLCGet("diameter") = 1 /\ TLCGet("stats").initial = 0
====
