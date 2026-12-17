-------------------------- MODULE Randomization ------------------------------
LOCAL INSTANCE Naturals
LOCAL INSTANCE FiniteSets
LOCAL INSTANCE TLC

LOCAL Unsupported(op) == Assert(FALSE, "Randomization!" \o op \o " is not supported by tla-rs")

RandomSubset(k, S) == Unsupported("RandomSubset")

RandomSetOfSubsets(k, n, S) == Unsupported("RandomSetOfSubsets")

TestRandomSetOfSubsets(k, n, S) ==
              [i \in 1..5 |-> Cardinality(RandomSetOfSubsets(k, n, S))]
=============================================================================
