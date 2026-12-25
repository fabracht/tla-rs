---- MODULE Post ----
EXTENDS Naturals, TLC
CONSTANT Limit
VARIABLE x

ASSUME TLCSet(1, 0)

Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ TLCSet(1, x + 1)
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Small == x < 2
Reaches9 == <>(x = 9)

AllFound == TLCGet("distinct") = Limit
Statistics == <<TLCGet("generated"), TLCGet("distinct"), TLCGet("queue"), TLCGet("diameter"), TLCGet("level")>> = <<4, 4, 0, 4, 0>>
StatisticsRecord == TLCGet("stats") = [distinct |-> 4, generated |-> 4, initial |-> 1, queue |-> 0, diameter |-> 4, worker |-> 0, duration |-> TLCGet("duration")]
Register == TLCGet(1) = 3
TooFew == TLCGet("distinct") = 9
NotBoolean == TLCGet("distinct")
Divides == TLCGet("distinct") = 1 \div 0
ReadsState == x = 3
Constant == Limit = 4
WithParameter(a) == TLCGet("distinct") = a
Printed == PrintT("printed once") /\ TLCGet("distinct") = 4
NotReached == PrintT("not reached") /\ TLCGet("distinct") = 4
====
