---- MODULE LocalInfix ----
EXTENDS Naturals
LOCAL INSTANCE LocalCat
LOCAL a \prec b == a > b
G == <<1>> \o <<2>> = 42 /\ 2 \prec 1
====
