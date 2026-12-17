------------------------------- MODULE TLCExt -------------------------------
LOCAL INSTANCE TLC
LOCAL INSTANCE Integers

LOCAL Unsupported(op) == Assert(FALSE, "TLCExt!" \o op \o " is not supported by tla-rs")

AssertEq(a, b) ==
    IF a # b THEN
        /\ PrintT("Assertion failed")
        /\ PrintT(a)
        /\ PrintT(b)
        /\ a = b
    ELSE a = b

AssertError(err, exp) == Unsupported("AssertError")

TLCGetOrDefault(key, defaultVal) == Unsupported("TLCGetOrDefault")

TLCGetAndSet(key, Op(_, _), val, defaultVal) == Unsupported("TLCGetAndSet")

Trace == Unsupported("Trace")

CounterExample == Unsupported("CounterExample")

ToTrace(CE) == Unsupported("ToTrace")

TLCModelValue(str) == Unsupported("TLCModelValue")

TLCDefer(expression) == Unsupported("TLCDefer")

TLCNoOp(val) == val

PickSuccessor(exp) == Unsupported("PickSuccessor")

TLCCache(expression, closure) == expression

TLCFP(var) == Unsupported("TLCFP")

TLCEvalDefinition(definitionName) == Unsupported("TLCEvalDefinition")
=============================================================================
