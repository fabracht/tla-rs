---- MODULE Mid ----
EXTENDS Naturals
VARIABLE z
J == INSTANCE Leaf WITH w <- z * 2
MidEn == J!LeafEn
====
