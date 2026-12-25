---- MODULE InfixLetChain ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == LET a \oplus b == a + b
           a \ominus b == IF a <= 0 THEN b ELSE (a \oplus b) + (b \oplus a)
           a \odot b == IF a <= 0 THEN b ELSE (a \ominus b) + (b \ominus a)
           a \otimes b == IF a <= 0 THEN b ELSE (a \odot b) + (b \odot a)
           a \oslash b == IF a <= 0 THEN b ELSE (a \otimes b) + (b \otimes a)
           a \bigcirc b == IF a <= 0 THEN b ELSE (a \oslash b) + (b \oslash a)
           a \bullet b == IF a <= 0 THEN b ELSE (a \bigcirc b) + (b \bigcirc a)
           a \star b == IF a <= 0 THEN b ELSE (a \bullet b) + (b \bullet a)
           a \sqcap b == IF a <= 0 THEN b ELSE (a \star b) + (b \star a)
           a \sqcup b == IF a <= 0 THEN b ELSE (a \sqcap b) + (b \sqcap a)
           a \uplus b == IF a <= 0 THEN b ELSE (a \sqcup b) + (b \sqcup a)
           a \wr b == IF a <= 0 THEN b ELSE (a \uplus b) + (b \uplus a)
           a ## b == IF a <= 0 THEN b ELSE (a \wr b) + (b \wr a)
           a $$ b == IF a <= 0 THEN b ELSE (a ## b) + (b ## a)
           a %% b == IF a <= 0 THEN b ELSE (a $$ b) + (b $$ a)
           a && b == IF a <= 0 THEN b ELSE (a %% b) + (b %% a)
           a ** b == IF a <= 0 THEN b ELSE (a && b) + (b && a)
           a ++ b == IF a <= 0 THEN b ELSE (a ** b) + (b ** a)
           a -- b == IF a <= 0 THEN b ELSE (a ++ b) + (b ++ a)
           a // b == IF a <= 0 THEN b ELSE (a -- b) + (b -- a)
           a !! b == IF a <= 0 THEN b ELSE (a // b) + (b // a)
           a ?? b == IF a <= 0 THEN b ELSE (a !! b) + (b !! a)
           a ^^ b == IF a <= 0 THEN b ELSE (a ?? b) + (b ?? a)
           a | b == IF a <= 0 THEN b ELSE (a ^^ b) + (b ^^ a)
       IN x' = (0 | x) + 0 /\ y' = 1 - y
Inv == x = 0
====
