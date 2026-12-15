---- MODULE module_scoped_let_beside_unscoped ----
EXTENDS MSLUBase
VARIABLES v
DefOp(x) == x + 100
DefOp2(x) == x + 200
DefSet == 50..51
DefSet2 == 60..61
I == INSTANCE MSLUBase
Init == v = <<<<Set, Op(1), UseBase>>, <<I!Set, I!Op(1), I!UseBase>>, LET L == INSTANCE MSLUBase IN <<L!Set, L!Op(1), L!UseBase>>>>
Next == UNCHANGED v
AsTLC == v = <<<<50..51, 101, <<50..51, 101>>>>, <<60..61, 201, <<50..51, 101>>>>, <<1..2, 201, <<50..51, 101>>>>>>
====
