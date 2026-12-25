---- MODULE UnnamedNested ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
INSTANCE UnnamedMiddle WITH u <- x, d <- 5
Inv == L!Val = x /\ L!Const = 5 /\ L!Deep!C = 6 /\ Twice = 2 * x
====
