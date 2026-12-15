---- MODULE module_scoped_named_directive ----
EXTENDS MSNBase
MyInv == x < 2
RootInv == x < 9
UsesRootInv == RootInv
ReplacedUse == UsesRootInv = (x < 2)
MyInit == x = 1
====
