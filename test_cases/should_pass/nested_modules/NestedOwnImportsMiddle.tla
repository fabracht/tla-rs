---- MODULE NestedOwnImportsMiddle ----
EXTENDS Naturals
---- MODULE Own ----
INSTANCE NestedLibrary
F == Ten + 3
====
LOCAL INSTANCE NestedLibrary
LOCAL D == INSTANCE Own
InMiddle == D!F
====
