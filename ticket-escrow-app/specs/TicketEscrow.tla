---------------------------- MODULE TicketEscrow ----------------------------
EXTENDS Naturals, FiniteSets

CONSTANTS
    Buyers,          \* e.g. {1, 2}
    FacePrice,       \* e.g. 100
    ResalePrice,     \* e.g. 80 (<= FacePrice)
    PrimaryFee,      \* e.g. 10 (10% of FacePrice)
    ResaleFee,       \* e.g. 4  (5% of ResalePrice)
    RefundFee,       \* e.g. 5  (<= FacePrice)
    MaxResales       \* state-space bound on resale cycles

ASSUME FacePrice > 0
ASSUME ResalePrice > 0 /\ ResalePrice <= FacePrice
ASSUME PrimaryFee <= FacePrice
ASSUME ResaleFee <= ResalePrice
ASSUME RefundFee <= FacePrice

VARIABLES
    status,             \* "Available" | "Held" | "Issued" | "ListedForResale" | "CheckedIn" | "Refunded"
    owner,              \* 0 (none) or element of Buyers
    totalBuyerPaid,
    escrowHeld,
    organizerPayable,
    platformFee,
    sellerPayout,
    refunded,
    appliedKeys,        \* set of idempotency keys already committed
    resaleCount

vars == <<status, owner, totalBuyerPaid, escrowHeld, organizerPayable,
          platformFee, sellerPayout, refunded, appliedKeys, resaleCount>>

Init ==
    /\ status = "Available"
    /\ owner = 0
    /\ totalBuyerPaid = 0
    /\ escrowHeld = 0
    /\ organizerPayable = 0
    /\ platformFee = 0
    /\ sellerPayout = 0
    /\ refunded = 0
    /\ appliedKeys = {}
    /\ resaleCount = 0

Hold(b) ==
    /\ status = "Available"
    /\ status' = "Held"
    /\ owner' = b
    /\ UNCHANGED <<totalBuyerPaid, escrowHeld, organizerPayable, platformFee,
                   sellerPayout, refunded, appliedKeys, resaleCount>>

ExpireHold ==
    /\ status = "Held"
    /\ status' = "Available"
    /\ owner' = 0
    /\ UNCHANGED <<totalBuyerPaid, escrowHeld, organizerPayable, platformFee,
                   sellerPayout, refunded, appliedKeys, resaleCount>>

\* 決済確定（冪等キー k を使用：再送時は no-op として二重計上を防ぐ）
ConfirmPurchase(b, k) ==
    IF k \in appliedKeys THEN
        UNCHANGED vars
    ELSE
        /\ status = "Held"
        /\ owner = b
        /\ status' = "Issued"
        /\ totalBuyerPaid' = totalBuyerPaid + FacePrice
        /\ escrowHeld' = escrowHeld + FacePrice
        /\ appliedKeys' = appliedKeys \cup {k}
        /\ UNCHANGED <<owner, organizerPayable, platformFee, sellerPayout, refunded, resaleCount>>

ListForResale(b) ==
    /\ status = "Issued"
    /\ owner = b
    /\ resaleCount < MaxResales
    /\ status' = "ListedForResale"
    /\ UNCHANGED <<owner, totalBuyerPaid, escrowHeld, organizerPayable, platformFee,
                   sellerPayout, refunded, appliedKeys, resaleCount>>

CancelResale(b) ==
    /\ status = "ListedForResale"
    /\ owner = b
    /\ status' = "Issued"
    /\ UNCHANGED <<owner, totalBuyerPaid, escrowHeld, organizerPayable, platformFee,
                   sellerPayout, refunded, appliedKeys, resaleCount>>

BuyResale(b, k) ==
    IF k \in appliedKeys THEN
        UNCHANGED vars
    ELSE
        /\ status = "ListedForResale"
        /\ owner /= b
        /\ status' = "Issued"
        /\ owner' = b
        /\ totalBuyerPaid' = totalBuyerPaid + ResalePrice
        /\ platformFee' = platformFee + ResaleFee
        /\ sellerPayout' = sellerPayout + (ResalePrice - ResaleFee)
        /\ appliedKeys' = appliedKeys \cup {k}
        /\ resaleCount' = resaleCount + 1
        /\ UNCHANGED <<escrowHeld, organizerPayable, refunded>>

CheckIn ==
    /\ status = "Issued"
    /\ status' = "CheckedIn"
    /\ escrowHeld' = escrowHeld - FacePrice
    /\ organizerPayable' = organizerPayable + (FacePrice - PrimaryFee)
    /\ platformFee' = platformFee + PrimaryFee
    /\ UNCHANGED <<owner, totalBuyerPaid, sellerPayout, refunded, appliedKeys, resaleCount>>

Refund ==
    /\ status = "Issued"
    /\ status' = "Refunded"
    /\ escrowHeld' = escrowHeld - FacePrice
    /\ refunded' = refunded + (FacePrice - RefundFee)
    /\ platformFee' = platformFee + RefundFee
    /\ UNCHANGED <<owner, totalBuyerPaid, organizerPayable, sellerPayout, appliedKeys, resaleCount>>

Next ==
    \/ (\E b \in Buyers : Hold(b))
    \/ ExpireHold
    \/ (\E b \in Buyers : ConfirmPurchase(b, <<"confirm", b>>))
    \/ (\E b \in Buyers : ListForResale(b))
    \/ (\E b \in Buyers : CancelResale(b))
    \/ (\E b \in Buyers : BuyResale(b, <<"resale", b, resaleCount>>))
    \/ CheckIn
    \/ Refund

Spec == Init /\ [][Next]_vars /\ WF_vars(ExpireHold)

\* --- Safety Invariants ---

TypeOK ==
    /\ status \in {"Available", "Held", "Issued", "ListedForResale", "CheckedIn", "Refunded"}
    /\ owner \in ({0} \cup Buyers)
    /\ (status = "Available" => owner = 0)
    /\ (status \in {"Held", "Issued", "ListedForResale", "CheckedIn"} => owner \in Buyers)

AccountingConservation ==
    escrowHeld + organizerPayable + platformFee + sellerPayout + refunded = totalBuyerPaid

EscrowMatchesSeat ==
    escrowHeld = (IF status \in {"Issued", "ListedForResale"} THEN FacePrice ELSE 0)

NoDoubleSettlement ==
    /\ (organizerPayable > 0 => refunded = 0)
    /\ (refunded > 0 => organizerPayable = 0)

\* --- Liveness ---

HoldEventuallyResolves ==
    (status = "Held") ~> (status /= "Held")

=============================================================================
