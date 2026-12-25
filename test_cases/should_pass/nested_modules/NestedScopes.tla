---- MODULE NestedScopes ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Add(a) == a + x
a ++ b == a + b + 1
Twice(a) == 2 * a
RECURSIVE Sum(_)
Sum(n) == IF n = 0 THEN 0 ELSE n + Sum(n - 1)
square[n \in 0..3] == n * n
---- MODULE Leaf ----
EXTENDS FiniteSets
CONSTANT c, Apply(_)
VARIABLE y
Foo == Add(c) + y + Sum(3) + square[2] + (1 ++ 1)
Size == Cardinality({1, 2})
Mapped == Apply(c)
====
---- MODULE Extending ----
EXTENDS Leaf
Bar == Foo + Size
====
---- MODULE Holding ----
CONSTANT d
J == INSTANCE Leaf WITH c <- d, y <- x, Apply <- Twice
---- MODULE Deep ----
Reach == J!Foo + d
====
D == INSTANCE Deep
Both == <<J!Foo, D!Reach>>
====
Foo == 100
I == INSTANCE Leaf WITH c <- 1, y <- x, Apply <- Twice
P(c) == INSTANCE Leaf WITH y <- 0, Apply <- Twice
E == INSTANCE Extending WITH c <- 1, y <- 0, Apply <- Twice
H == INSTANCE Holding WITH d <- 2
InLet == LET L == INSTANCE Leaf WITH c <- 3, y <- 0, Apply <- Twice IN L!Foo
Inv ==
  /\ Foo = 100
  /\ I!Foo = 14 + x + x
  /\ I!Mapped = 2
  /\ P(2)!Foo = 15 + x
  /\ E!Bar = 16 + x
  /\ H!Both = <<15 + x + x, 17 + x + x>>
  /\ H!D!Reach = 17 + x + x
  /\ InLet = 16 + x
====
