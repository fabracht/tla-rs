---- MODULE recursive_infix ----
EXTENDS Naturals
VARIABLE x
RECURSIVE _ \otimes _, Sum(_), _ / _, _ \oplus _
a \otimes b == IF b = 0 THEN a ELSE (a + 1) \otimes (b - 1)
Sum(n) == IF n = 0 THEN 0 ELSE n / (n - 1)
a / b == Sum(b) + a
a \oplus b == IF b = 0 THEN a ELSE LET inc(q) == q + 1 IN inc(a) \oplus (b - 1)
Init == x = 0
Next == x < 3 /\ x' = x \otimes 1
InvTop == x \otimes 3 = x + 3
InvMutual == Sum(4) = 10 /\ 6 / 3 = 12
InvLetInside == x \oplus 3 = x + 3
InvLet ==
  LET RECURSIVE _ ++ _
      a ++ b == IF b = 0 THEN a + x ELSE (a + 1) ++ (b - 1)
  IN 2 ++ 3 = 5 + x
Forward(k) ==
  LET RECURSIVE _ ++ _, F(_), _ ** _
      F(n) == IF n = 0 THEN k ELSE n ++ (n - 1)
      a ++ b == IF b = 0 THEN a ELSE (a + 1) ** (b - 1)
      a ** b == IF b = 0 THEN 10 * a ELSE (a + 1) ++ (b - 1)
  IN <<2 ++ 3, 2 ** 3, 2 ++ 4, F(0), F(2)>>
InvForward == Forward(7) = <<50, 5, 6, 7, 30>> /\ Forward(x)[4] = x
====
