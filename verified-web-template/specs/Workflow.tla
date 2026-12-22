---------------------------- MODULE Workflow ----------------------------
EXTENDS Naturals, FiniteSets

CONSTANTS
    QuotaLimit,     \* e.g. 10
    StepAmount,     \* e.g. 4
    Keys            \* e.g. {"k1", "k2"}

ASSUME QuotaLimit > 0
ASSUME StepAmount > 0 /\ StepAmount <= QuotaLimit

VARIABLES
    status,         \* "Draft" | "Active" | "Archived"
    used,
    remaining,
    appliedKeys

vars == <<status, used, remaining, appliedKeys>>

Init ==
    /\ status = "Draft"
    /\ used = 0
    /\ remaining = QuotaLimit
    /\ appliedKeys = {}

Publish ==
    /\ status = "Draft"
    /\ status' = "Active"
    /\ UNCHANGED <<used, remaining, appliedKeys>>

Reserve(k) ==
    IF k \in appliedKeys THEN
        UNCHANGED vars
    ELSE
        /\ status = "Active"
        /\ remaining >= StepAmount
        /\ used' = used + StepAmount
        /\ remaining' = remaining - StepAmount
        /\ appliedKeys' = appliedKeys \cup {k}
        /\ UNCHANGED status

Release(k) ==
    IF k \in appliedKeys THEN
        UNCHANGED vars
    ELSE
        /\ status = "Active"
        /\ used >= StepAmount
        /\ used' = used - StepAmount
        /\ remaining' = remaining + StepAmount
        /\ appliedKeys' = appliedKeys \cup {k}
        /\ UNCHANGED status

Archive ==
    /\ status = "Active"
    /\ status' = "Archived"
    /\ UNCHANGED <<used, remaining, appliedKeys>>

Next ==
    \/ Publish
    \/ (\E k \in Keys : Reserve(k))
    \/ (\E k \in Keys : Release(k))
    \/ Archive

Spec == Init /\ [][Next]_vars /\ WF_vars(Publish)

TypeOK ==
    /\ status \in {"Draft", "Active", "Archived"}
    /\ used \in 0..QuotaLimit
    /\ remaining \in 0..QuotaLimit

QuotaConservation ==
    used + remaining = QuotaLimit

DraftEventuallyLeaves ==
    (status = "Draft") ~> (status /= "Draft")

=============================================================================
