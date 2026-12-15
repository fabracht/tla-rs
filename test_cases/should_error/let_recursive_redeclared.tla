---- MODULE let_recursive_redeclared ----
EXTENDS Naturals
VARIABLE x
DefinedThenDeclared == LET G(k) == k  RECURSIVE G(_)  G(k) == IF k = 0 THEN 0 ELSE G(k - 1) IN G(2)
DefinedTwice == LET G == 1  G == 2 IN G
RecursiveDefinedTwice == LET RECURSIVE G(_)  G(k) == 1  G(k) == 2 IN G(1)
DeclaredTwice == LET RECURSIVE G(_)  RECURSIVE G(_)  G(k) == IF k = 0 THEN 0 ELSE G(k - 1) IN G(2)
DeclaredTwiceInOne == LET RECURSIVE G(_), G(_)  G(k) == 1 IN G(1)
OtherArity == LET RECURSIVE G(_)  G(a, b) == 1 IN G(1, 2)
DeclaredNotDefined == LET A == 1  RECURSIVE G(_) IN A
Declared == LET A == 1  RECURSIVE G(_)  G(k) == IF k = 0 THEN A ELSE G(k - 1) IN G(2) = 1
TwoArguments == LET RECURSIVE Sum(_, _)  Sum(m, n) == IF n = 0 THEN m ELSE Sum(m + 1, n - 1) IN Sum(1, 2) = 3
Init == x = 0
Next == x' = x
====
