---- MODULE subexpression_operators ----
EXTENDS Integers, Sequences, SelectedOps
VARIABLE x
I == INSTANCE SelectedOps
S == {7}
Precedence == 1 + 2 * 3
Range == 1..2 \cup S
Negated == -4 * 2
Product == (SUBSET S) \X S
User == 1 & 2 | 3
Dollar == 9 $ 2 = 7
Circ == <<1>> \circ <<2>> \o <<3>>
PrefixForm == &(5, 6)
QualifiedInfix == I!+(3, 4)
Mixed == 2 + 3 & 4
QualifiedUser == I!&(1, 2) + 1
Power == 2 ^ 3 * 2
Checks == /\ Precedence!1 = 1 /\ Precedence!2 = 6 /\ Precedence!2!1 = 2
          /\ Range!1 = 1..2 /\ Range!2 = {7}
          /\ Negated!1 = 8 /\ Negated!1!2 = 2
          /\ Product!1 = {{}, {7}}
          /\ User!1 = 12 /\ User!2 = 3
          /\ Dollar!1 = 7 /\ Dollar!1!1 = 9
          /\ Circ!1 = <<1, 2>> /\ Circ!2 = <<3>>
          /\ PrefixForm!1 = 5 /\ PrefixForm!2 = 6
          /\ QualifiedInfix!1 = 3 /\ QualifiedInfix!2 = 4
          /\ Mixed!1 = 2 /\ Mixed!2 = 34
          /\ QualifiedUser!1 = 12 /\ QualifiedUser!1!1 = 1 /\ QualifiedUser!2 = 1
          /\ Power!1 = 8 /\ Power!2 = 2
          /\ I!Sum3!1 = 1 /\ I!Sum3!2!2 = 3
ASSUME Checks
Init == x = 0
Next == x' = (x + 1) % 2
Selected == x \in {Mixed!2 - 34, User!2 - 2}
====
