---- MODULE AbsX ----
EXTENDS Naturals
VARIABLES y, w
En == ENABLED (w' > w)
En3 == ENABLED <<y' = y>>_<<w>>
====
