A line of prose.
  ---- MODULE module_preamble_indented ----
  EXTENDS Naturals
  VARIABLE x
  Init == x = 0
  Next == UNCHANGED x
  InvOk == x = 0
  ====
