---- MODULE CopiesNet ----
EXTENDS Naturals
VARIABLES v, w
INSTANCE CopiesNode
P(k) == INSTANCE CopiesNode WITH v <- w + k
Q(k) == INSTANCE CopiesNode WITH v <- w
Inside == \A k \in 0..2 : P(k)!Val = w + k
====
