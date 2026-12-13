---- MODULE let_infix_definitions ----
EXTENDS Naturals
VARIABLE x

Init == x = 0
Next == LET a \oplus b == (a + b) % 3 IN x' = x \oplus 1

InvSucc == LET a \succ b == a > b IN 2 \succ 1
InvNotSucc == LET a \succ b == a > b IN ~(1 \succ 2)
InvSymbol == LET a ** b == a * b + 1 IN 2 ** 3 = 7
InvConcat == LET a \o b == 10 * a + b IN 1 \o 2 \o 3 = 123
InvMapsTo == LET a :> b == 10 * a + b IN 2 :> 3 = 23
InvMerge == LET a @@ b == 100 * a + b IN 1 @@ 2 = 102
InvOminus == LET a \ominus b == a * b IN 2 \ominus 3 = 6
InvChained == LET a \prec b == a < b
                  a \preceq b == a \prec b \/ a = b
              IN 1 \preceq 1 /\ 1 \preceq 2 /\ ~(2 \preceq 1)
InvNested == LET a \ll b == a + b IN LET c == 1 \ll 2 IN c = 3
InvMixed == LET n == 4
                a \gg b == a - b
                double(k) == 2 * k
            IN double(n \gg 1) = 6
InvState == LET a \sqcap b == a + b IN x \sqcap 0 \in 0..2
====
