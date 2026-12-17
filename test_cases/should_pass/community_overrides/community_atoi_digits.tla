---- MODULE community_atoi_digits ----
EXTENDS Integers, IOUtils
VARIABLE x

Init == x \in {atoi("٣٤"), atoi("-１２"), atoi("+0"), atoi("-2147483648"), atoi("2147483647")}
Next == UNCHANGED x

Parsed == x \in {34, -12, 0, -2147483647 - 1, 2147483647}
====
