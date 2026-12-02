---- MODULE infix_disjunction_continued ----
EXTENDS Naturals
VARIABLE x

Wrapped(n) ==
    IF n = 1 \/ n = 2
       \/ n = 3 THEN "lo"
    ELSE "hi"

OneLine(n) == IF n = 1 \/ n = 2 \/ n = 3 THEN "lo" ELSE "hi"

Body(n) == n = 1 \/ n = 2
    \/ n = 3

Parens(n) == (n = 1) \/ (n = 2)
                 \/ (n = 3)

Init == x = 0
Next == x' = x
InvAgree == \A n \in 0..4 : /\ Wrapped(n) = OneLine(n)
                            /\ Body(n) = (n \in 1..3)
                            /\ Parens(n) = (n \in 1..3)
====
