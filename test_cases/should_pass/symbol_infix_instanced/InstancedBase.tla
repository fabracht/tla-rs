---- MODULE InstancedBase ----
EXTENDS Naturals
a :> b == a + b
a @@ b == a * b
a (+) b == a + 10 * b
a \prec b == a * 100 + b
====
