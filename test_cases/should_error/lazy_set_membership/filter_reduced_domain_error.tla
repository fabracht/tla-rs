---- MODULE filter_reduced_domain_error ----
EXTENDS Naturals
VARIABLE x
Init == x = "a"
Next == UNCHANGED x
Inv == x \notin {s \in ({"a", "b"} \cap STRING) : 10 \div (IF s = "b" THEN 0 ELSE 1) > 0}
====
