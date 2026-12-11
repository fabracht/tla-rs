---- MODULE let_operator_argument_fan_out ----
EXTENDS Naturals, ApLib
VARIABLES x, y
f[k \in {0}] ==
  LET H1(z) == z >= 0
      H2(z) == IF z < 100 THEN Apply(H1, z) ELSE Apply(H1, z + 1)
      H3(z) == IF z < 100 THEN Apply(H2, z) ELSE Apply(H2, z + 1)
      H4(z) == IF z < 100 THEN Apply(H3, z) ELSE Apply(H3, z + 1)
      H5(z) == IF z < 100 THEN Apply(H4, z) ELSE Apply(H4, z + 1)
      H6(z) == IF z < 100 THEN Apply(H5, z) ELSE Apply(H5, z + 1)
      H7(z) == IF z < 100 THEN Apply(H6, z) ELSE Apply(H6, z + 1)
      H8(z) == IF z < 100 THEN Apply(H7, z) ELSE Apply(H7, z + 1)
      H9(z) == IF z < 100 THEN Apply(H8, z) ELSE Apply(H8, z + 1)
      H10(z) == IF z < 100 THEN Apply(H9, z) ELSE Apply(H9, z + 1)
      H11(z) == IF z < 100 THEN Apply(H10, z) ELSE Apply(H10, z + 1)
      H12(z) == IF z < 100 THEN Apply(H11, z) ELSE Apply(H11, z + 1)
      H13(z) == IF z < 100 THEN Apply(H12, z) ELSE Apply(H12, z + 1)
      H14(z) == IF z < 100 THEN Apply(H13, z) ELSE Apply(H13, z + 1)
      H15(z) == IF z < 100 THEN Apply(H14, z) ELSE Apply(H14, z + 1)
      H16(z) == IF z < 100 THEN Apply(H15, z) ELSE Apply(H15, z + 1)
      H17(z) == IF z < 100 THEN Apply(H16, z) ELSE Apply(H16, z + 1)
      H18(z) == IF z < 100 THEN Apply(H17, z) ELSE Apply(H17, z + 1)
      H19(z) == IF z < 100 THEN Apply(H18, z) ELSE Apply(H18, z + 1)
      H20(z) == IF z < 100 THEN Apply(H19, z) ELSE Apply(H19, z + 1)
  IN Apply(H20, k)
Init == x = 0 /\ y = TRUE
Next == x' = (x + 1) % 3 /\ y' = f'[0]
Inv == y
====
