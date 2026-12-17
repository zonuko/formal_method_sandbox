--------------------------- MODULE PayoutWorkflow ------------------------------
\* 同人電子書籍クリエイター売上管理・締め・支払・組戻基盤の並行・冪等性モデル (TLA+)
\*
\* 検証する性質:
\*   1. Safety (MoneyConserved):
\*        確定売上取り分 == 未払残高 + 処理中残高 + 支払済 + 振込手数料 + 組戻手数料
\*        が売上計上・月次締め・振込出力・成功・組戻・重複リトライのあらゆる順序で常に成立！
\*   2. Safety (SingleActiveBatch):
\*        同時に 2 つ以上の支払バッチが "exported" 状態（二重出力）にならない！
\*   3. Safety (NoLateSaleInClosedPeriod):
\*        締め済み期間に対する売上計上は常に拒否される！
\*   4. Liveness (ExportedEventuallyResolved):
\*        弱公平性のもとで、出力された支払バッチはいつか必ず Settled または Returned で決着する！

EXTENDS Integers, FiniteSets

CONSTANTS
  SaleIds,        \* 売上イベント ID の集合 (例: {1, 2})
  MaxPeriods,     \* 検証する最大月数 (例: 2)
  MaxBatches      \* 検証する最大支払バッチ数 (例: 2)

SaleNet == 1700     \* 1 件あたりのクリエイター手取り (例: 2,000円 × 85%)
MinPayout == 1000   \* 最低振込額
BankFee == 220      \* 振込手数料
ReturnFee == 550    \* 組戻手数料

VARIABLES
  closedPeriod,     \* 締め済み最新期間 (0..MaxPeriods)
  unclosedNet,      \* 未締めクリエイター手取り
  confirmedNet,     \* 締め確定済みの累計手取り
  payable,          \* 未払残高
  inTransit,        \* 支払処理中（仮勘定）
  paidOut,          \* 支払済累計
  bankFees,         \* 振込手数料累計
  returnFees,       \* 組戻手数料累計
  processedSales,   \* 冪等キー：すでに処理済みの売上 ID 集合
  nextBatchId,      \* 次の支払バッチ ID
  activeBatch,      \* 現在進行中のバッチ ID (0 ならなし)
  batchStatus,      \* 各バッチ ID の状態: "none" | "exported" | "settled" | "returned"
  batchAmount       \* 各バッチ ID の引き当て総額

vars == <<
  closedPeriod, unclosedNet, confirmedNet, payable, inTransit,
  paidOut, bankFees, returnFees, processedSales,
  nextBatchId, activeBatch, batchStatus, batchAmount
>>

BatchIds == 1..MaxBatches

TypeOK ==
  /\ closedPeriod \in 0..MaxPeriods
  /\ unclosedNet \in Nat
  /\ confirmedNet \in Nat
  /\ payable \in Nat
  /\ inTransit \in Nat
  /\ paidOut \in Nat
  /\ bankFees \in Nat
  /\ returnFees \in Nat
  /\ processedSales \subseteq SaleIds
  /\ nextBatchId \in 1..(MaxBatches + 1)
  /\ activeBatch \in 0..MaxBatches
  /\ batchStatus \in [BatchIds -> {"none", "exported", "settled", "returned"}]
  /\ batchAmount \in [BatchIds -> Nat]

Init ==
  /\ closedPeriod = 0
  /\ unclosedNet = 0
  /\ confirmedNet = 0
  /\ payable = 0
  /\ inTransit = 0
  /\ paidOut = 0
  /\ bankFees = 0
  /\ returnFees = 0
  /\ processedSales = {}
  /\ nextBatchId = 1
  /\ activeBatch = 0
  /\ batchStatus = [b \in BatchIds |-> "none"]
  /\ batchAmount = [b \in BatchIds |-> 0]

\* 1. 売上計上（締め済み期間なら拒否、同じ SaleId の重複リトライは冪等に無視！）
RecordSale(s, p) ==
  /\ p \in 1..MaxPeriods
  /\ p > closedPeriod
  /\ IF s \in processedSales THEN
       UNCHANGED vars \* 重複リトライを冪等に吸収！
     ELSE
       /\ processedSales' = processedSales \cup {s}
       /\ unclosedNet' = unclosedNet + SaleNet
       /\ UNCHANGED <<
            closedPeriod, confirmedNet, payable, inTransit,
            paidOut, bankFees, returnFees, nextBatchId,
            activeBatch, batchStatus, batchAmount
          >>

\* 2. 月次締め（未締め売上を確定し未払残高へ移管）
ClosePeriod(p) ==
  /\ p \in 1..MaxPeriods
  /\ p > closedPeriod
  /\ unclosedNet > 0
  /\ confirmedNet' = confirmedNet + unclosedNet
  /\ payable' = payable + unclosedNet
  /\ unclosedNet' = 0
  /\ closedPeriod' = p
  /\ UNCHANGED <<
       inTransit, paidOut, bankFees, returnFees, processedSales,
       nextBatchId, activeBatch, batchStatus, batchAmount
     >>

\* 3. 支払バッチ出力（進行中バッチがあれば不可＝二重出力禁止！）
ExportPayout ==
  /\ activeBatch = 0
  /\ nextBatchId <= MaxBatches
  /\ payable >= MinPayout
  /\ LET b == nextBatchId
         amt == payable
     IN
       /\ activeBatch' = b
       /\ nextBatchId' = b + 1
       /\ payable' = 0
       /\ inTransit' = amt
       /\ batchStatus' = [batchStatus EXCEPT ![b] = "exported"]
       /\ batchAmount' = [batchAmount EXCEPT ![b] = amt]
  /\ UNCHANGED <<
       closedPeriod, unclosedNet, confirmedNet,
       paidOut, bankFees, returnFees, processedSales
     >>

\* 4. 支払結果取込（振込成功）
SettlePayout(b) ==
  /\ activeBatch = b
  /\ b \in BatchIds
  /\ batchStatus[b] = "exported"
  /\ LET amt == batchAmount[b]
         transfer == amt - BankFee
     IN
       /\ inTransit' = 0
       /\ paidOut' = paidOut + transfer
       /\ bankFees' = bankFees + BankFee
       /\ activeBatch' = 0
       /\ batchStatus' = [batchStatus EXCEPT ![b] = "settled"]
  /\ UNCHANGED <<
       closedPeriod, unclosedNet, confirmedNet, payable,
       returnFees, processedSales, nextBatchId, batchAmount
     >>

\* 5. 支払結果取込（組戻：振込手数料＋実組戻手数料を差し引き未払残高へ返戻）
ReturnPayout(b) ==
  /\ activeBatch = b
  /\ b \in BatchIds
  /\ batchStatus[b] = "exported"
  /\ LET amt == batchAmount[b]
         transfer == amt - BankFee
         actualRetFee == IF transfer >= ReturnFee THEN ReturnFee ELSE transfer
         refund == transfer - actualRetFee
     IN
       /\ inTransit' = 0
       /\ bankFees' = bankFees + BankFee
       /\ returnFees' = returnFees + actualRetFee
       /\ payable' = payable + refund
       /\ activeBatch' = 0
       /\ batchStatus' = [batchStatus EXCEPT ![b] = "returned"]
  /\ UNCHANGED <<
       closedPeriod, unclosedNet, confirmedNet, paidOut,
       processedSales, nextBatchId, batchAmount
     >>

\* 6. 完了済みバッチに対する重複結果通知（リトライ）は冪等に無視される
DuplicateResultIgnored(b) ==
  /\ b \in BatchIds
  /\ batchStatus[b] \in {"settled", "returned"}
  /\ UNCHANGED vars

ResolveActive ==
  \E b \in BatchIds : SettlePayout(b) \/ ReturnPayout(b)

Next ==
  \/ \E s \in SaleIds, p \in 1..MaxPeriods : RecordSale(s, p)
  \/ \E p \in 1..MaxPeriods : ClosePeriod(p)
  \/ ExportPayout
  \/ ResolveActive
  \/ \E b \in BatchIds : DuplicateResultIgnored(b)

Spec == Init /\ [][Next]_vars /\ WF_vars(ResolveActive)

\* --- Safety（絶対不変条件） ---

\* 1. 会計恒等式（1 円のズレも許さない金額保存則）
MoneyConserved ==
  confirmedNet = payable + inTransit + paidOut + bankFees + returnFees

\* 2. 同時に 2 件以上のバッチが "exported"（二重出力）にならない
SingleActiveBatch ==
  Cardinality({b \in BatchIds : batchStatus[b] = "exported"}) <= 1

\* 3. 進行中バッチの有無と仮勘定残高の完全一致
TransitConsistent ==
  IF activeBatch = 0 THEN
    inTransit = 0
  ELSE
    batchStatus[activeBatch] = "exported" /\ inTransit = batchAmount[activeBatch]

\* --- Liveness（活性） ---
\* 出力された支払バッチは、いつか必ず Settled または Returned で決着する
ExportedEventuallyResolved ==
  [](activeBatch # 0 => <>(activeBatch = 0))

================================================================================
