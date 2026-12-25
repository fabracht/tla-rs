---- MODULE InfixLiveChain ----
EXTENDS Integers
VARIABLE x
a ## b == a = b
a $$ b == IF a > 100 THEN (a ## b) /\ (b ## a) ELSE a = b
a && b == IF a > 100 THEN (a $$ b) /\ (b $$ a) ELSE a = b
a ?? b == IF a > 100 THEN (a && b) /\ (b && a) ELSE a = b
a %% b == IF a > 100 THEN (a ?? b) /\ (b ?? a) ELSE a = b
a ++ b == IF a > 100 THEN (a %% b) /\ (b %% a) ELSE a = b
a -- b == IF a > 100 THEN (a ++ b) /\ (b ++ a) ELSE a = b
a ** b == IF a > 100 THEN (a -- b) /\ (b -- a) ELSE a = b
a // b == IF a > 100 THEN (a ** b) /\ (b ** a) ELSE a = b
a ^^ b == IF a > 100 THEN (a // b) /\ (b // a) ELSE a = b
a \oplus b == IF a > 100 THEN (a ^^ b) /\ (b ^^ a) ELSE a = b
a \ominus b == IF a > 100 THEN (a \oplus b) /\ (b \oplus a) ELSE a = b
a \odot b == IF a > 100 THEN (a \ominus b) /\ (b \ominus a) ELSE a = b
a \oslash b == IF a > 100 THEN (a \odot b) /\ (b \odot a) ELSE a = b
a \otimes b == IF a > 100 THEN (a \oslash b) /\ (b \oslash a) ELSE a = b
a \sqcup b == IF a > 100 THEN (a \otimes b) /\ (b \otimes a) ELSE a = b
a \sqcap b == IF a > 100 THEN (a \sqcup b) /\ (b \sqcup a) ELSE a = b
a \uplus b == IF a > 100 THEN (a \sqcap b) /\ (b \sqcap a) ELSE a = b
a \prec b == IF a > 100 THEN (a \uplus b) /\ (b \uplus a) ELSE a = b
a \succ b == IF a > 100 THEN (a \prec b) /\ (b \prec a) ELSE a = b
a \sim b == IF a > 100 THEN (a \succ b) /\ (b \succ a) ELSE a = b
a \simeq b == IF a > 100 THEN (a \sim b) /\ (b \sim a) ELSE a = b
a \cong b == IF a > 100 THEN (a \simeq b) /\ (b \simeq a) ELSE a = b
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
P == []<>(x \cong 1)
====
