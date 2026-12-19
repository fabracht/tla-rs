---- MODULE ShadowMid ----
EXTENDS Naturals
VARIABLES q, r
G(Foo, Bar) == ENABLED (r' = r + Foo + Bar /\ q' = q)
EnParameter == G(1, 0)
EnQuantifier == \E Foo \in {1} : ENABLED (\E Bar \in {0} : r' = r + Foo + Bar /\ q' = q)
EnLet == ENABLED (LET Foo == 1 IN LET Bar == 0 IN r' = r + Foo + Bar /\ q' = q)
En == EnParameter /\ EnQuantifier /\ EnLet
Foo == 7
Bar == LET K == INSTANCE ShadowAbs WITH y <- q, w <- r IN K!W0
====
