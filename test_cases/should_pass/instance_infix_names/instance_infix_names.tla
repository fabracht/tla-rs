---- MODULE instance_infix_names ----
EXTENDS Naturals
VARIABLE y
a \sim b == a * 10 + b
Root(sim) == sim \sim 1
I == INSTANCE XS WITH sim <- y
J == INSTANCE XP WITH x <- y
Init == y = 0
Next == I!Step
Inv == J!Val(y) = y + 1 /\ Root(y) = y * 10 + 1
====
