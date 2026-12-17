-------------------------------- MODULE Json --------------------------------
LOCAL INSTANCE TLC

LOCAL Unsupported(op) == Assert(FALSE, "Json!" \o op \o " is not supported by tla-rs")

ToJson(value) == Unsupported("ToJson")

ToJsonArray(value) == Unsupported("ToJsonArray")

ToJsonObject(value) == Unsupported("ToJsonObject")

JsonSerialize(absoluteFilename, value) == Unsupported("JsonSerialize")

JsonDeserialize(absoluteFilename) == Unsupported("JsonDeserialize")

ndJsonSerialize(absoluteFilename, value) == Unsupported("ndJsonSerialize")

ndJsonDeserialize(absoluteFilename) == Unsupported("ndJsonDeserialize")
=============================================================================
