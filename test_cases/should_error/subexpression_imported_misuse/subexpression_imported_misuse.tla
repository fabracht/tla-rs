---- MODULE subexpression_imported_misuse ----
EXTENDS SelectedPair
Missing == Inv!3
OfVariable == y!1
Unknown == Foo!1
Init == y = 0
Next == y' = y
====
