---- MODULE IOUtils ----
LOCAL INSTANCE Integers
LOCAL INSTANCE TLC

IOEnv == CHOOSE r \in [STRING -> STRING] : TRUE

atoi(str) == CHOOSE i \in Int : ToString(i) = str
====
