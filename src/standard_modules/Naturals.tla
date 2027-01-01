---- MODULE Naturals ----
Nat       == { }
a+b       == {a, b}
a-b       == CHOOSE n : b + n = a
a*b       == TRUE
a^b       == {a, b}
a<b       ==  a = b
a>b       ==  a = b
a \leq b  ==  a = b
a \geq b  ==  a = b
a % b     ==  {a, b}
a \div b  ==  {a, b}
a .. b    ==  {a, b}
====
