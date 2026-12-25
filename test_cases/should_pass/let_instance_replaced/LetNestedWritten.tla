---- MODULE LetNestedWritten ----
EXTENDS ReplacedBase
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
NewOp(a) == a + 200
NewSet == 60..61
K == INSTANCE ReplacedTop
Inv ==
  /\ <<K!H!J!Op(1), K!H!J!Set>> = <<201, 60..61>>
  /\ LET L == INSTANCE ReplacedHolder
     IN  /\ L!J!Op(1) = 201
         /\ L!J!Set = 1..2
         /\ L!UseJ = <<201, 60..61, <<201, 60..61>>>>
         /\ L!J!Use = <<201, 60..61>>
  /\ LET T == INSTANCE ReplacedTop
     IN  /\ T!H!J!Set = 1..2
         /\ T!H!UseJ = <<201, 60..61, <<201, 60..61>>>>
         /\ T!UseH = <<201, 60..61, T!H!UseJ>>
====
