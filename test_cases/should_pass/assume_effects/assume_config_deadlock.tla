---- MODULE assume_config_deadlock ----
EXTENDS TLC
VARIABLE x
ASSUME TLCGet("config").deadlock = FALSE
Init == x = 0
Next == x' = x
====
