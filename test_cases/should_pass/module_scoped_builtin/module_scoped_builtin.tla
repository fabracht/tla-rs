---- MODULE module_scoped_builtin ----
EXTENDS Integers
VARIABLES x, y
I == INSTANCE MSBNat
Small == {0}
Init == x \in {n \in {-1, 0, 1, 2} : I!Ok(n)} /\ y \in {n \in {-1, 0, 1} : n \in Nat}
Next == UNCHANGED <<x, y>>
====
