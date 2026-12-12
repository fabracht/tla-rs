---- MODULE prefix_minus_precedence ----
EXTENDS Integers
VARIABLE x
a ** b == a * 10 + b
a \odot b == a * 10 + b
Init == x = 3
Next == x' = x
InvDivNegated == -7 \div 2 = -3
InvDivParenthesized == (-7) \div 2 = -4
InvDivPlus == -7 \div 2 + 10 = 7
InvDivSubtracted == 1 - -7 \div 2 = 4
InvPowerNegated == -2 ^ 2 = -4
InvModOfNegative == -7 % 3 = 2
InvProduct == -7 * 2 * 3 = -42
InvSum == -x + 1 = -2
InvUserProduct == -2 ** 3 = -23
InvUserProductChain == -2 ** 3 ** 4 = -234
InvOdot == -2 \odot 3 = -23
InvDoubleNegatedDiv == - -7 \div 2 = 3
InvDoubleNegatedPower == - -2 ^ 2 = 4
====
