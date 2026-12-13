---- MODULE let_infix_word_operator ----
EXTENDS Naturals
VARIABLE x
oplus(p, q) == 1000
Init == x = 0
Next == UNCHANGED x
InvSameLet == LET a \o b == a + b
                  o(p, q) == 1000
              IN (1 \o 2) + o(0, 0) = 1003
InvWordFirst == LET ominus(p, q) == 1000
                    a \ominus b == a + b
                IN (1 \ominus 2) + ominus(0, 0) = 1003
InvTopLevel == LET a \oplus b == a + b IN (1 \oplus 2) + oplus(0, 0) = 1003
====
