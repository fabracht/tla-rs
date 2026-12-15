---- MODULE unbounded_quantifiers ----
EXTENDS Naturals

VARIABLE x

H == INSTANCE Hashing

Commutes == \A a, b : a + b = b + a

Witnessed == \E y : y = x

Hidden == \EE y : [](y = x)

Converge == \AA y, z : <>(y = z)

THEOREM Symmetric == \A a, b : a = b => b = a

THEOREM \A n : n \in Nat => n + 0 = n

Init == x = 0

Next == x' = H!Step(x)

====
