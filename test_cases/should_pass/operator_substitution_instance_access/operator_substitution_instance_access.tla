---- MODULE operator_substitution_instance_access ----
EXTENDS OSIBase
VARIABLES v
DefOp(x) == x + 100
DefSet == 50..51
I == INSTANCE OSIBase
K == INSTANCE OSIHolder
Init == v = <<<<Op(1), Set, Num, UseBase>>, <<I!Op(1), I!Set, I!Num, I!UseBase>>, <<K!J!Op(1), K!J!Set, K!J!Num, K!UseJ>>,
              LET L == INSTANCE OSIHolder IN <<L!J!Op(1), L!J!Set, L!J!Num>>, LET L == INSTANCE OSIBase IN <<L!Op(1), L!Set, L!Num>>>>
Next == UNCHANGED v
AsTLC == v = <<<<101, 50..51, 9, <<101, 50..51, 9>>>>, <<2, 1..2, 1, <<101, 50..51, 9>>>>,
               <<2, 1..2, 1, <<2, 1..2, 1, <<101, 50..51, 9>>>>>>, <<2, 1..2, 1>>, <<2, 1..2, 1>>>>
====
