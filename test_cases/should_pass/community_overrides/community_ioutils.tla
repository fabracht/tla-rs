---- MODULE community_ioutils ----
EXTENDS Integers, IOUtils
VARIABLE x

Init == x \in {atoi("42"), atoi("-7"), atoi("+3"), atoi("0")}
Next == UNCHANGED x

Environment ==
    /\ "PATH" \in DOMAIN IOEnv
    /\ IOEnv.PATH = IOEnv["PATH"]
    /\ IOEnv.PATH \in STRING
    /\ x \in {42, -7, 3, 0}
====
