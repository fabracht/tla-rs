---- MODULE lazy_instance_argument ----
EXTENDS Integers
VARIABLE x
I == INSTANCE Lib
Init == x = 0
Next == UNCHANGED x
InvInstance == I!Second(1 \div (x - x), TRUE)
====
