---- MODULE tlcget_config ----
EXTENDS TLC
ASSUME TLCGet("config").mode = "bfs" /\ TLCGet("config").worker = 1
ASSUME TLCGet("config").deadlock = FALSE
====
