--------------------------- MODULE BankTransferBuggy ---------------------------
\* ロックなしで 2 つの送金プロセスが並行動作する「わざとバグを入れた」モデル。
\* TLC で検証すると、MoneyConserved (総額 = 20) を破る反例トレースが自動発見される！

EXTENDS Integers

VARIABLES alice, bob, pc, readAmt

vars == <<alice, bob, pc, readAmt>>

Procs == {"p1", "p2"}
TransferAmt == 5

TypeOK ==
  /\ alice \in Int
  /\ bob \in Int
  /\ pc \in [Procs -> {"read", "write", "done"}]
  /\ readAmt \in [Procs -> Int]

\* 初期状態：Alice=10, Bob=10（合計 20）
Init ==
  /\ alice = 10
  /\ bob = 10
  /\ pc = [p \in Procs |-> "read"]
  /\ readAmt = [p \in Procs |-> 0]

\* ステップ 1：Alice の残高を読み取る（まだ書き戻していない！）
ReadStep(p) ==
  /\ pc[p] = "read"
  /\ alice >= TransferAmt
  /\ readAmt' = [readAmt EXCEPT ![p] = alice]
  /\ pc' = [pc EXCEPT ![p] = "write"]
  /\ UNCHANGED <<alice, bob>>

\* ステップ 2：さっき読んだ値から 5 円引いて Alice に書き戻し、Bob に 5 円足す
\* → 他のプロセスが途中で Alice を変更していても上書きしてしまう（Lost Update バグ）！
WriteStep(p) ==
  /\ pc[p] = "write"
  /\ alice' = readAmt[p] - TransferAmt
  /\ bob' = bob + TransferAmt
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ UNCHANGED readAmt

Next ==
  \/ \E p \in Procs : ReadStep(p) \/ WriteStep(p)
  \/ (\A p \in Procs : pc[p] = "done") /\ UNCHANGED vars

Spec == Init /\ [][Next]_vars

\* 絶対に守られてほしい不変条件（Safety）：2 人の所持金の合計は常に 20 円
MoneyConserved == alice + bob = 20

================================================================================
