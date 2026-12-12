---- MODULE enabled_subscript_bound_name ----
EXTENDS Integers
CONSTANT Procs
VARIABLE pc
Init == pc = [self \in Procs |-> "a"]
p(self) == pc[self] = "a" /\ pc' = [pc EXCEPT ![self] = "b"]
Next == \E self \in Procs : p(self)
CanStep == \A self \in Procs : pc[self] = "a" => ENABLED <<Next>>_<<pc[self]>>
====
