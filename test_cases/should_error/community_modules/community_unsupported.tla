---- MODULE community_unsupported ----
EXTENDS Naturals, CSV
VARIABLE x
Init == x = CSVRecords("community_unsupported.csv")
Next == UNCHANGED x
====
