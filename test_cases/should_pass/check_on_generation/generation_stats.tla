---- MODULE generation_stats ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {0, 10}
Next == x < 3 /\ x' \in {x + 1, x + 5}
Seen == (0 :> <<1, 1>>) @@ (10 :> <<2, 1>>) @@ (1 :> <<3, 2>>) @@ (5 :> <<4, 2>>)
        @@ (2 :> <<5, 3>>) @@ (6 :> <<6, 3>>) @@ (3 :> <<7, 4>>) @@ (7 :> <<8, 4>>)
Inv == <<TLCGet("distinct"), TLCGet("level")>> = Seen[x]
====
