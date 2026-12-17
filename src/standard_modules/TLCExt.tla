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

TLCGetOrDefault(key, defaultVal) ==
  CHOOSE n : TRUE

TLCGetAndSet(key, Op(_, _), val, defaultVal) ==
  LET oldVal == TLCGetOrDefault(key, defaultVal)
  IN CHOOSE v \in {oldVal} : TLCSet(key, Op(oldVal, val))

Trace == TRUE

CounterExample == Unsupported("CounterExample")

ToTrace(CE) == Unsupported("ToTrace")

TLCModelValue(str) ==
  CHOOSE v : ToString(v) = str

TLCDefer(expression) == TRUE

TLCNoOp(val) == val

PickSuccessor(exp) == Unsupported("PickSuccessor")

TLCCache(expression, closure) == expression

TLCFP(var) == Unsupported("TLCFP")

TLCEvalDefinition(definitionName) == Unsupported("TLCEvalDefinition")
=============================================================================
