---- MODULE UYOuter ----
EXTENDS Naturals
VARIABLES a, b
Inner == INSTANCE UYDef WITH y <- a, z <- b
Stay == Inner!Idle
====
