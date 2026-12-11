---- MODULE lazy_argument_instance_binder ----
EXTENDS Integers
VARIABLE x
I == INSTANCE Lib
Init == x = 0
Next == UNCHANGED x
InvInstance == I!Op(1 \div x)
====
