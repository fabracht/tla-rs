---- MODULE module_scoped_beside_unscoped_value ----
EXTENDS MSUVDefs
VARIABLES v
I == INSTANCE MSUVDefs
Init == v = <<Num, Str, UseDefs, <<I!Num, I!Str, I!UseDefs>>, LET L == INSTANCE MSUVDefs IN <<L!Num, L!Str, L!UseDefs>>>>
Next == UNCHANGED v
AsTLC == v = <<9, "r", <<9, "r">>, <<5, "b", <<9, "r">>>>, <<5, "b", <<9, "r">>>>>>
====
