---- MODULE symbol_infix_ops ----
EXTENDS Naturals
VARIABLE x

a ** b == a * b + 1
a ++ b == 10 * a + b * b
a -- b == a * b - 1
a // b == a \div b
a ^^ b == a ^ b
a %% b == a % b
a ## b == <<a, b>>
a && b == a * b + 1
a $$ b == {a, b}
a ?? b == IF a = 0 THEN b ELSE a
a !! b == a * 10 + b
a |- b == a <= b
a -| b == a >= b
a |= b == a = b
a =| b == a /= b
a <: b == a \in b
a ... b == a .. (b + 1)
a ::= b == a = b
a := b == a = b
a || b == 10 * a + b * b
a (+) b == 10 * a + b * b
a (-) b == a * b - 1
a (.) b == a * b + 1
a (/) b == a \div b
a (\X) b == a * b + 1

Init == x = 0
Next == x' = 1 - x

InvStar == 2 ** 3 = 7
InvStarPlus == 2 ** 3 ++ 4 = 86
InvPlusStar == 4 ++ 2 ** 3 = 89
InvPlusLeft == 1 ++ 2 ++ 3 = 149
InvPlusMinus == 5 ++ 3 - 1 = 54
InvMinusPlus == 5 - 3 ++ 1 = 21
InvPlusDash == 2 ++ 3 -- 2 = 45
InvDashLeft == 3 -- 2 -- 2 = 9
InvStarDash == 2 ** 3 -- 2 = 13
InvSlashes == 7 // 2 ++ 1 = 31
InvCarets == 3 ** 2 ^^ 2 = 13
InvPercents == 7 %% 2 ** 2 = 2
InvHashes == 1 ## 2 ^ 2 = <<1, 4>>
InvAmps == 2 && 3 ++ 4 = 86
InvDollars == 1 $$ 2 ^ 3 = {1, 8}
InvQuestions == 0 ?? 2 ^ 2 = 4
InvBangs == 1 !! 2 ^ 2 = 14
InvTurnstile == 3 |- 2 ++ 1
InvTurnstileAnd == ~(1 |- 2 /\ 3 |- 1)
InvRevTurnstile == 30 -| 2 ++ 1
InvModels == 21 |= 2 ++ 1
InvRevModels == 20 =| 2 ++ 1
InvSubType == 2 <: 1 .. 3
InvEllipsis == 1 ... 1 ++ 1 = 1 .. 12
InvSubTypeEllipsis == 2 <: 1 ... 1
InvColonColonEq == 21 ::= 2 ++ 1
InvColonEq == 21 := 2 ++ 1
InvBars == 2 || 3 ** 1 = 36
InvOplus == 5 (+) 3 - 1 = 54
InvOminus == 2 ++ 3 (-) 2 = 45
InvOdot == 2 (.) 3 ++ 4 = 86
InvOslash == 7 (/) 2 ++ 1 = 31
InvOslashAlias == 7 \oslash 2 = 3
InvOtimes == 4 ++ 2 (\X) 3 = 89
InvState == x ** x \in {1, 2}
InvUnicode ==
    /\ 1 ⊢ 2
    /\ 2 ⊣ 1
    /\ 2 ⊨ 2
    /\ 2 ⩴ 2
    /\ 2 ≔ 2
    /\ (2 ‖ 3) = 29
    /\ (0 ⁇ 3) = 3
    /\ (2 ‼ 3) = 23
    /\ (1 … 2) = 1 .. 3
====
