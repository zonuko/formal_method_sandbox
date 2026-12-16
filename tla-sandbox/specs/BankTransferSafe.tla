--------------------------- MODULE BankTransferSafe ----------------------------
\* 排他ロック (lock) を導入してレースコンディションを修正したモデル。
\* 1. Safety (安全性): TypeOK, NonNegative, MoneyConserved が全状態で常に成立
\* 2. Liveness (活性): 弱公平性 WF_vars(Next) のもとで、いつか必ず全送金が完了する (<>AllDone)

EXTENDS Integers

VARIABLES alice, bob, lock, pc, readAmt

vars == <<alice, bob, lock, pc, readAmt>>

Procs == {"p1", "p2"}
TransferAmt == 5

TypeOK ==
  /\ alice \in Int
  /\ bob \in Int
  /\ lock \in {"none"} \cup Procs
  /\ pc \in [Procs -> {"acquire", "read", "write", "release", "done"}]
  /\ readAmt \in [Procs -> Int]

Init ==
  /\ alice = 10
  /\ bob = 10
  /\ lock = "none"
  /\ pc = [p \in Procs |-> "acquire"]
  /\ readAmt = [p \in Procs |-> 0]

\* 1. ロック取得（空いているときだけ取得できる）
AcquireLock(p) ==
  /\ pc[p] = "acquire"
  /\ lock = "none"
  /\ lock' = p
  /\ pc' = [pc EXCEPT ![p] = "read"]
  /\ UNCHANGED <<alice, bob, readAmt>>

\* 2. 残高読み取り（残高不足なら送金せずそのままロック解放へ）
ReadStep(p) ==
  /\ pc[p] = "read"
  /\ lock = p
  /\ IF alice >= TransferAmt THEN
       /\ readAmt' = [readAmt EXCEPT ![p] = alice]
       /\ pc' = [pc EXCEPT ![p] = "write"]
     ELSE
       /\ pc' = [pc EXCEPT ![p] = "release"]
       /\ UNCHANGED readAmt
  /\ UNCHANGED <<alice, bob, lock>>

\* 3. 残高更新
WriteStep(p) ==
  /\ pc[p] = "write"
  /\ lock = p
  /\ alice' = readAmt[p] - TransferAmt
  /\ bob' = bob + TransferAmt
  /\ pc' = [pc EXCEPT ![p] = "release"]
  /\ UNCHANGED <<lock, readAmt>>

\* 4. ロック解放
ReleaseLock(p) ==
  /\ pc[p] = "release"
  /\ lock = p
  /\ lock' = "none"
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ UNCHANGED <<alice, bob, readAmt>>

Step(p) == AcquireLock(p) \/ ReadStep(p) \/ WriteStep(p) \/ ReleaseLock(p)

Next ==
  \/ \E p \in Procs : Step(p)
  \/ (\A p \in Procs : pc[p] = "done") /\ UNCHANGED vars

\* 弱公平性 (WF): 実行可能なステップがある限り、システムは永遠にサボらない
Spec == Init /\ [][Next]_vars /\ WF_vars(\E p \in Procs : Step(p))

\* --- Safety（悪いことは絶対に起きない） ---
NonNegative == alice >= 0 /\ bob >= 0
MoneyConserved == alice + bob = 20

\* --- Liveness（良いことがいつか必ず起きる） ---
AllDone == \A p \in Procs : pc[p] = "done"
EventuallyAllDone == <>AllDone

================================================================================
