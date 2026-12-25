---- MODULE ExtendedStepDoubling ----
EXTENDS StepOperators
VARIABLE x

D0(a) == Set(a, a)
D1(a) == D0(<<a, a>>)
D2(a) == D1(<<a, a>>)
D3(a) == D2(<<a, a>>)
D4(a) == D3(<<a, a>>)
D5(a) == D4(<<a, a>>)
D6(a) == D5(<<a, a>>)
D7(a) == D6(<<a, a>>)
D8(a) == D7(<<a, a>>)
D9(a) == D8(<<a, a>>)
D10(a) == D9(<<a, a>>)
D11(a) == D10(<<a, a>>)
D12(a) == D11(<<a, a>>)
D13(a) == D12(<<a, a>>)
D14(a) == D13(<<a, a>>)
D15(a) == D14(<<a, a>>)
D16(a) == D15(<<a, a>>)
D17(a) == D16(<<a, a>>)
D18(a) == D17(<<a, a>>)
D19(a) == D18(<<a, a>>)
D20(a) == D19(<<a, a>>)
D21(a) == D20(<<a, a>>)
D22(a) == D21(<<a, a>>)
Init == x = 0
Next == x' \in 0..3 /\ (D22(x) \/ x < 2)
====
