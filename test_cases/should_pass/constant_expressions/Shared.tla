---- MODULE Shared ----
EXTENDS Naturals

CONSTANT Limit

Weight[i \in 0..3] == IF i = 0 THEN Limit ELSE Weight[i - 1] + 1

Below == {i \in 0..9 : i < Limit}
====
