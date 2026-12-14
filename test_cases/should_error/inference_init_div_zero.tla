---- MODULE inference_init_div_zero ----
EXTENDS Naturals
VARIABLE x
Init == x = 1 \div 0
Next == x' = x
Inv == x >= 0
====
