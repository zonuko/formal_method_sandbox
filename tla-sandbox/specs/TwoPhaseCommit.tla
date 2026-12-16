--------------------------- MODULE TwoPhaseCommit ------------------------------
\* 分散システムの古典プロトコル「二相コミット (Two-Phase Commit / 2PC)」の TLA+ 仕様。
\* 複数のリソースマネージャ (RM) が分散トランザクションを実行するとき、
\*   - 一部の RM が Committed で別の RM が Aborted になる（一貫性崩壊）が絶対に起きないこと
\* を全状態探索でモデル検査する。

CONSTANT RM \* リソースマネージャの集合（cfg で {r1, r2, r3} を指定）

VARIABLES
  rmState,    \* 各 RM の状態: "working" | "prepared" | "committed" | "aborted"
  tmState,    \* コーディネータ (TM) の状態: "init" | "done"
  tmPrepared, \* TM が「準備完了 (Prepared)」を受け取った RM の集合
  msgs        \* ネットワーク上を流れたメッセージの集合（順序入れ替え・重複・遅延を自然にモデル化！）

vars == <<rmState, tmState, tmPrepared, msgs>>

Messages ==
  [type : {"Prepared"}, rm : RM] \cup
  [type : {"Commit", "Abort"}]

TypeOK ==
  /\ rmState \in [RM -> {"working", "prepared", "committed", "aborted"}]
  /\ tmState \in {"init", "done"}
  /\ tmPrepared \subseteq RM
  /\ msgs \subseteq Messages

Init ==
  /\ rmState = [r \in RM |-> "working"]
  /\ tmState = "init"
  /\ tmPrepared = {}
  /\ msgs = {}

\* Phase 1a: RM がローカル処理を準備完了し、TM へ Prepared メッセージを送る
RMPrepare(r) ==
  /\ rmState[r] = "working"
  /\ rmState' = [rmState EXCEPT ![r] = "prepared"]
  /\ msgs' = msgs \cup {[type |-> "Prepared", rm |-> r]}
  /\ UNCHANGED <<tmState, tmPrepared>>

\* RM は準備完了前なら自発的に Abort してよい（障害やタイムアウトのモデル化）
RMChooseToAbort(r) ==
  /\ rmState[r] = "working"
  /\ rmState' = [rmState EXCEPT ![r] = "aborted"]
  /\ UNCHANGED <<tmState, tmPrepared, msgs>>

\* Phase 1b: TM が RM からの Prepared メッセージを受信して記録する
TMRcvPrepared(r) ==
  /\ tmState = "init"
  /\ [type |-> "Prepared", rm |-> r] \in msgs
  /\ tmPrepared' = tmPrepared \cup {r}
  /\ UNCHANGED <<rmState, tmState, msgs>>

\* Phase 2a (Commit): 全員から Prepared を受け取ったときだけ TM は Commit を発行できる
TMCommit ==
  /\ tmState = "init"
  /\ tmPrepared = RM
  /\ tmState' = "done"
  /\ msgs' = msgs \cup {[type |-> "Commit"]}
  /\ UNCHANGED <<rmState, tmPrepared>>

\* Phase 2a (Abort): まだ完了前なら TM はいつでも Abort を発行できる
TMAbort ==
  /\ tmState = "init"
  /\ tmState' = "done"
  /\ msgs' = msgs \cup {[type |-> "Abort"]}
  /\ UNCHANGED <<rmState, tmPrepared>>

\* Phase 2b: RM が Commit / Abort 通知を受け取って最終状態に遷移する
RMRcvCommitMsg(r) ==
  /\ [type |-> "Commit"] \in msgs
  /\ rmState' = [rmState EXCEPT ![r] = "committed"]
  /\ UNCHANGED <<tmState, tmPrepared, msgs>>

RMRcvAbortMsg(r) ==
  /\ [type |-> "Abort"] \in msgs
  /\ rmState' = [rmState EXCEPT ![r] = "aborted"]
  /\ UNCHANGED <<tmState, tmPrepared, msgs>>

Next ==
  \/ TMCommit \/ TMAbort
  \/ \E r \in RM :
       TMRcvPrepared(r) \/ RMPrepare(r) \/ RMChooseToAbort(r)
       \/ RMRcvCommitMsg(r) \/ RMRcvAbortMsg(r)

Spec == Init /\ [][Next]_vars

\* --- 核心の不変条件 (Safety) ---
\* 1. 一貫性: ある RM が committed かつ別の RM が aborted になることは絶対にない！
Consistent ==
  \A r1, r2 \in RM : ~(rmState[r1] = "committed" /\ rmState[r2] = "aborted")

\* 2. ネットワーク上に Commit と Abort の両方が同時に存在することは絶対にない！
NoConflictingDecisions ==
  ~([type |-> "Commit"] \in msgs /\ [type |-> "Abort"] \in msgs)

================================================================================
