---- MODULE parameterized_instance_variable_TTrace_1795904102 ----
EXTENDS Sequences, TLCExt, parameterized_instance_variable, Toolbox, Naturals, TLC

_expression ==
    LET parameterized_instance_variable_TEExpression == INSTANCE parameterized_instance_variable_TEExpression
    IN parameterized_instance_variable_TEExpression!expression
----

_trace ==
    LET parameterized_instance_variable_TETrace == INSTANCE parameterized_instance_variable_TETrace
    IN parameterized_instance_variable_TETrace!trace
----

_inv ==
    ~(
        TLCGet("level") = Len(_TETrace)
        /\
        a = (2)
        /\
        b = (1)
    )
----

_init ==
    /\ a = _TETrace[1].a
    /\ b = _TETrace[1].b
----

_next ==
    /\ \E i,j \in DOMAIN _TETrace:
        /\ \/ /\ j = i + 1
              /\ i = TLCGet("level")
        /\ a  = _TETrace[i].a
        /\ a' = _TETrace[j].a
        /\ b  = _TETrace[i].b
        /\ b' = _TETrace[j].b

\* Uncomment the ASSUME below to write the states of the error trace
\* to the given file in Json format. Note that you can pass any tuple
\* to `JsonSerialize`. For example, a sub-sequence of _TETrace.
    \* ASSUME
    \*     LET J == INSTANCE Json
    \*         IN J!JsonSerialize("parameterized_instance_variable_TTrace_1795904102.json", _TETrace)

=============================================================================

 Note that you can extract this module `parameterized_instance_variable_TEExpression`
  to a dedicated file to reuse `expression` (the module in the 
  dedicated `parameterized_instance_variable_TEExpression.tla` file takes precedence 
  over the module `parameterized_instance_variable_TEExpression` below).

---- MODULE parameterized_instance_variable_TEExpression ----
EXTENDS Sequences, TLCExt, parameterized_instance_variable, Toolbox, Naturals, TLC

expression == 
    [
        \* To hide variables of the `parameterized_instance_variable` spec from the error trace,
        \* remove the variables below.  The trace will be written in the order
        \* of the fields of this record.
        a |-> a
        ,b |-> b
        
        \* Put additional constant-, state-, and action-level expressions here:
        \* ,_stateNumber |-> _TEPosition
        \* ,_aUnchanged |-> a = a'
        
        \* Format the `a` variable as Json value.
        \* ,_aJson |->
        \*     LET J == INSTANCE Json
        \*     IN J!ToJson(a)
        
        \* Lastly, you may build expressions over arbitrary sets of states by
        \* leveraging the _TETrace operator.  For example, this is how to
        \* count the number of times a spec variable changed up to the current
        \* state in the trace.
        \* ,_aModCount |->
        \*     LET F[s \in DOMAIN _TETrace] ==
        \*         IF s = 1 THEN 0
        \*         ELSE IF _TETrace[s].a # _TETrace[s-1].a
        \*             THEN 1 + F[s-1] ELSE F[s-1]
        \*     IN F[_TEPosition - 1]
    ]

=============================================================================



Parsing and semantic processing can take forever if the trace below is long.
 In this case, it is advised to uncomment the module below to deserialize the
 trace from a generated binary file.

\*
\*---- MODULE parameterized_instance_variable_TETrace ----
\*EXTENDS IOUtils, parameterized_instance_variable, TLC
\*
\*trace == IODeserialize("parameterized_instance_variable_TTrace_1795904102.bin", TRUE)
\*
\*=============================================================================
\*

---- MODULE parameterized_instance_variable_TETrace ----
EXTENDS parameterized_instance_variable, TLC

trace == 
    <<
    ([a |-> 0,b |-> 0]),
    ([a |-> 1,b |-> 0]),
    ([a |-> 2,b |-> 0]),
    ([a |-> 2,b |-> 1])
    >>
----


=============================================================================

---- CONFIG parameterized_instance_variable_TTrace_1795904102 ----

INVARIANT
    _inv

CHECK_DEADLOCK
    \* CHECK_DEADLOCK off because of PROPERTY or INVARIANT above.
    FALSE

INIT
    _init

NEXT
    _next

CONSTANT
    _TETrace <- _trace

ALIAS
    _expression
=============================================================================
\* Generated on Sat Nov 28 14:15:02 PST 2026