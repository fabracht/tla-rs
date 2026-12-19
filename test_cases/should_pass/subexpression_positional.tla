---- MODULE subexpression_positional ----
EXTENDS Naturals
VARIABLE x

c == 2
Bullets == /\ c * 10
           /\ c * 20
           /\ c * 30
Chain == (c = 2) /\ (c = 3) /\ (c = 4)
Sum == c + 1 + 5
Branch == IF c > 0 THEN c - 1 ELSE 9
All == \A y \in {1, 2}, z \in {3} : y + z > c
Arms == CASE c = 1 -> 10 [] c = 2 -> 20 [] OTHER -> 30
Local == LET z == 1 IN z + c
Apply == <<c, 5>>[2]
Field == [a |-> c, b |-> 5].a
Call(p, q) == p * q
Called == Call(3, 4)
Param(p) == /\ p + 100
            /\ c + p
Labeled == /\ first:: c + 1
           /\ second:: c + 2
Nested == /\ c
          /\ \/ c + 7
             \/ c + 8
Implied == /\ c = 2
           /\ c = 3
           => c = 9
Selected == LET D == /\ 1 + 1
                     /\ 2 + 2
            IN D!2

ASSUME Bullets!1 = 20 /\ Bullets!3 = 60
ASSUME Chain!1 = FALSE /\ Chain!1!1 /\ Chain!1!1!1 = 2 /\ Chain!2 = FALSE
ASSUME Sum!1 = 3 /\ Sum!2 = 5 /\ Sum!<< = 3 /\ Sum!>> = 5
ASSUME Branch!1 /\ Branch!2 = 1 /\ Branch!3 = 9
ASSUME All!1 = {1, 2} /\ All!2 = {3} /\ All!(1, 3) /\ All!(1, 3)!1 = 4
ASSUME Arms!1!1 = FALSE /\ Arms!2!2 = 20 /\ Arms!3!2 = 30
ASSUME Local!1 = 3
ASSUME Apply!1 = <<2, 5>> /\ Apply!2 = 2
ASSUME Field!1 = [a |-> 2, b |-> 5] /\ Field!2 = "a"
ASSUME Called!1 = 3 /\ Called!2 = 4
ASSUME Param(4)!1 = 104 /\ Param(4)!2 = 6
ASSUME Labeled!first = 3 /\ Labeled!second!1 = 2
ASSUME Nested!2!1 = 9 /\ Nested!2!2 = 10
ASSUME Implied!1 = FALSE /\ Implied!1!2 = FALSE /\ Implied!2 = FALSE
ASSUME Selected = 4

TypeOK == /\ x \in 0..3
          /\ x < 2
Step == \/ x < 2 /\ x' = x + 1
        \/ x = 2 /\ x' = 0
        \/ x' = 99
Live == /\ []<>(x = 0)
        /\ <>[](x = 99)
Init == x = 0
Next == Step!1 \/ Step!2
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Safe == TypeOK!1
Progress == Live!1
====
