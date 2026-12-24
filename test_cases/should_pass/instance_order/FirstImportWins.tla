---- MODULE FirstImportWins ----
EXTENDS Naturals, FirstExtended, SecondExtended
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
INSTANCE FirstImport
INSTANCE SecondImport
N == INSTANCE FirstImportHolder
INSTANCE OwnInstance
Inv ==
  /\ D = 1
  /\ FirstD = 1
  /\ SecondD = 2
  /\ L!One = 1
  /\ FirstL = 1
  /\ SecondL = 7
  /\ N!D = 1
  /\ N!Seen = <<1, 1>>
  /\ E = 3
  /\ FirstE = 3
  /\ SecondE = 4
  /\ K!Reached = 7
  /\ K!K!One = 7
  /\ Own = 7
====
