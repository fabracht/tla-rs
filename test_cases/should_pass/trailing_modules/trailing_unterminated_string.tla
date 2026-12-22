---- MODULE trailing_unterminated_string ----
EXTENDS Naturals
VARIABLE x
A == INSTANCE Good WITH y <- x
Init == x = 0
Next == x' = 1 - x
Inv == A!TypeOK
====
---- MODULE Broken ----
Foo == "unterminated
====
---- MODULE Good ----
VARIABLE y
TypeOK == y \in {0, 1}
====
