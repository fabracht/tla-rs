---- MODULE Chain ----
EXTENDS Naturals

VARIABLE x

Counter == INSTANCE Counting WITH n <- x

Add0(v) == v

Add1(v) == Add0(v) + 1

Add2(v) == Add1(v) + 0

Add3(v) == Add2(v) + 1

Add4(v) == Add3(v) + 0

Add5(v) == Add4(v) + 1

Add6(v) == Add5(v) + 0

Add7(v) == Add6(v) + 1

Add8(v) == Add7(v) + 0

Add9(v) == Add8(v) + 1

Add10(v) == Add9(v) + 0

Add11(v) == Add10(v) + 1

Add12(v) == Add11(v) + 0

Add13(v) == Add12(v) + 1

Add14(v) == Add13(v) + 0

Add15(v) == Add14(v) + 1

Add16(v) == Add15(v) + 0

Add17(v) == Add16(v) + 1

Add18(v) == Add17(v) + 0

Add19(v) == Add18(v) + 1

Add20(v) == Add19(v) + 0

Add21(v) == Add20(v) + 1

Add22(v) == Add21(v) + 0

Step(next) ==
  LET same == next
      again == same
  IN Counter!Advance(again)

Init == x = 0

Next == x < 60 /\ Step(Add22(x) - 10)

InvAdd == Add22(x) = x + 11

InvBound == x <= 60
====
