---- MODULE NestedLocalNamesLibrary ----
EXTENDS Naturals
LOCAL INSTANCE NestedLibrary
LOCAL J == INSTANCE NestedLibrary
LOCAL LocalD == 10
ThroughJ == J!Ten
---- MODULE Extended ----
InExtended == Ten
====
---- MODULE Instanced ----
Use == Ten + J!Ten + LocalD
====
====
