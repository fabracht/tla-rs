---- MODULE unbounded_choose_override ----
EXTENDS Naturals
CONSTANT Value
VARIABLE x
NoValue == CHOOSE v : v \notin Value
Init == x = NoValue
Next == x' \in Value
InvTyped == x \in Value \cup {NoValue}
====
