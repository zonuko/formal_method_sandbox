# TLA+ 完全解説ガイド：文法・モデル検査・3 モデル徹底読解

このガイドでは、`tla-sandbox` にある 3 つの TLA+ 仕様の中身を、**高校〜大学 1 年レベル**で 1 行ずつ理解できるように解説します。

- [specs/BankTransferBuggy.tla](../specs/BankTransferBuggy.tla) — ロックなしの並行送金（TLC が反例トレースを自動発見！）
- [specs/BankTransferSafe.tla](../specs/BankTransferSafe.tla) — ロック導入後の Safety（安全性）＋ Liveness（活性）完全検証
- [specs/TwoPhaseCommit.tla](../specs/TwoPhaseCommit.tla) — 分散プロトコル「二相コミット (2PC)」の一貫性検証

---

## 第 1 部：モデル検査の仕組みと TLA+ 基本文法チートシート

### 1.1 TLC は裏側で何をしているの？（樹形図の全探索）

TLA+ で書くのは「プログラム」ではなく **「状態（スナップショット）が 1 歩ごとにどう変わるかのルールブック」** です。

1. まず **初期状態 (`Init`)** を 1 個（または複数）置く。
2. その状態から **遷移ルール (`Next`)** に当てはまる「次の状態」をすべて列挙する（枝分かれする樹形図／グラフを作る）。
3. 新しく見つかったすべての状態について、**不変条件 (`INVARIANT`)** が破られていないかチェックする。
4. もし 1 つでも破られた状態を見つけたら、**初期状態からそこに到達するまでの最短経路（反例トレース）** を画面に表示して終了！
5. すべての到達可能な状態を調べ尽くしてエラーがなければ、「このモデルにはバグが存在しない」と確定する！

> **ポイント**: 普通の単体テストは「人間が思いついた 2〜3 パターン」しか試しませんが、TLC は **並行スレッドのあり得るすべての割り込み順序（インターリービング）** を 100% 網羅探索します。

### 1.2 TLA+ 文法・記号チートシート（この 15 個で全部読める！）

| TLA+ の書き方 | 意味 | 具体例 |
|---|---|---|
| `EXTENDS Integers` | 標準ライブラリ（整数や `+`, `-`, `>=`）を読み込む | `EXTENDS Integers` |
| `CONSTANT RM` | 外から `.cfg` ファイルで差し込む定数 | `RM = {r1, r2, r3}` |
| `VARIABLES a, b` | システムの「状態」を表す変数（時間の経過で変わる） | `VARIABLES alice, bob` |
| `<<a, b>>` | タプル（複数の変数をひとまとめにする） | `vars == <<alice, bob>>` |
| `/\` | **かつ（AND）**。行頭に並べると「全部同時に成り立つ」の箇条書きになる | `/\ x = 1` `/\ y = 2` |
| `\/` | **または（OR）**。`Next` で「起き得る行動の選択肢」を並べるのに使う | `\/ ActionA \/ ActionB` |
| `~` | 否定（NOT） | `~(a /\ b)` |
| `\in`, `\cup`, `\subseteq` | 集合の「属する ($\in$)」「和集合 ($\cup$)」「部分集合 ($\subseteq$)」 | `msgs' = msgs \cup {m}` |
| `\A x \in S : P` | すべての $x \in S$ について $P$（$\forall$） | `\A p \in Procs : pc[p] = "done"` |
| `\E x \in S : P` | ある $x \in S$ が存在して $P$（$\exists$） | `\E p \in Procs : Step(p)` |
| `x'`（プライム） | **「この 1 ステップが終わった後の `x` の値」**（代入ではなく「今の値と次の値の関係式」！） | `alice' = alice - 5` |
| `UNCHANGED <<a, b>>` | このステップで `a` と `b` は変化しない（`a' = a /\ b' = b` の省略） | `UNCHANGED <<alice, bob>>` |
| `[p \in S \|-> v]` | 集合 `S` の各要素 `p` を値 `v` に対応させる連想配列（関数） | `[p \in Procs \|-> "read"]` |
| `[f EXCEPT ![p] = v]` | 連想配列 `f` のうち、キー `p` の値だけ `v` に変えた新しい配列 | `[pc EXCEPT ![p] = "done"]` |
| `[][Next]_vars` | 「すべてのステップは `Next` に従うか、何も変わらない（stuttering）のどちらか」 | `Spec == Init /\ [][Next]_vars` |
| `<>P` | **「いつか必ず `P` が成り立つ」**（時間論理 Eventually） | `EventuallyAllDone == <>AllDone` |
| `WF_vars(A)` | **弱公平性（Weak Fairness）**: アクション `A` がずっと実行可能なら、永遠にサボられずいつか実行される | `WF_vars(\E p \in Procs : Step(p))` |

> **超つまずくポイント：`x' = x + 1` は「代入」ではなく「等式」！**
> 普通のプログラミング言語だと `alice = alice - 5` のように「変えない変数」は何も書かなくて良いですが、TLA+ は論理式なので、**変わらない変数にも必ず `UNCHANGED ...` と明示する** 必要があります（書かないと「次のステップで何でも好きな値にワープしてよい」という意味になってしまいます！）。

---

## 第 2 部：`BankTransferBuggy.tla` の徹底解説（反例トレースの実況！）

対象コード: [`specs/BankTransferBuggy.tla`](../specs/BankTransferBuggy.tla) / [`BankTransferBuggy.cfg`](../specs/BankTransferBuggy.cfg)

### 2.1 コードの中身を 1 行ずつ読む

- **登場人物**: `Procs == {"p1", "p2"}`（同時に動く 2 つの送金スレッド）。どちらも Alice（初期 10 円）から Bob（初期 10 円）へ 5 円送金しようとする。
- **状態変数 4 つ**:
  - `alice`, `bob`: 2 人の残高
  - `pc`: 各プロセスが今どの行にいるか（プログラムカウンタ：`"read"` → `"write"` → `"done"`）
  - `readAmt`: 各プロセスがステップ 1 でメモした「さっき見た Alice の残高」

```tla
ReadStep(p) ==
  /\ pc[p] = "read"                     \* ガード条件：p がまだ "read" 段階にいること
  /\ alice >= TransferAmt               \* 残高が 5 円以上あることを確認
  /\ readAmt' = [readAmt EXCEPT ![p] = alice]  \* 今の残高をメモする
  /\ pc' = [pc EXCEPT ![p] = "write"]   \* 次は "write" 段階へ進む
  /\ UNCHANGED <<alice, bob>>           \* まだ残高自体は動かしていない！

WriteStep(p) ==
  /\ pc[p] = "write"                    \* ガード条件：p が "write" 段階にいること
  /\ alice' = readAmt[p] - TransferAmt  \* メモした古い残高から 5 円引いて上書き！
  /\ bob' = bob + TransferAmt           \* Bob に 5 円足す
  /\ pc' = [pc EXCEPT ![p] = "done"]
  /\ UNCHANGED readAmt
```

- `Next`: `p1` と `p2` の**どちらが次の 1 ステップを進めてもよい**（`\E p \in Procs : ReadStep(p) \/ WriteStep(p)`）。これが非決定的な並行実行（マルチスレッドの割り込み）をそのまま表しています！
- `MoneyConserved == alice + bob = 20`: どんな瞬間でも 2 人の所持金の合計は 20 円のままのはずだ（不変条件）。

### 2.2 実際に TLC が見つけた反例トレースを実況解説！

TLC を実行すると、わずか **0 秒** で次のような反例トレースが出力されます（実際の実行ログ）：

```text
Error: Invariant MoneyConserved is violated.
State 1: <Initial predicate>
  alice = 10, bob = 10, pc = [p1 |-> "read",  p2 |-> "read"],  readAmt = [p1 |-> 0,  p2 |-> 0]
State 2: <ReadStep("p1")>
  alice = 10, bob = 10, pc = [p1 |-> "write", p2 |-> "read"],  readAmt = [p1 |-> 10, p2 |-> 0]
State 3: <ReadStep("p2")>   ★ p1 が書き込む前に p2 が割り込んで 10 円を読んでしまった！
  alice = 10, bob = 10, pc = [p1 |-> "write", p2 |-> "write"], readAmt = [p1 |-> 10, p2 |-> 10]
State 4: <WriteStep("p1")>
  alice = 5,  bob = 15, pc = [p1 |-> "done",  p2 |-> "write"], readAmt = [p1 |-> 10, p2 |-> 10]
State 5: <WriteStep("p2")>  ★ 古い readAmt["p2"] = 10 から引いて 5 円で上書き！
  alice = 5,  bob = 20, pc = [p1 |-> "done",  p2 |-> "done"],  readAmt = [p1 |-> 10, p2 |-> 10]
```

**State 5 で `alice + bob = 5 + 20 = 25 ≠ 20`（5 円が空中から発生！）**
これが有名なデータベース／並行処理バグ **「ロストアップデート（Lost Update）」** です。人間が頭の中で追うより速く、TLC が最短 5 ステップの証拠を突きつけてくれます。

---

## 第 3 部：`BankTransferSafe.tla` の徹底解説（Safety + Liveness + 公平性）

対象コード: [`specs/BankTransferSafe.tla`](../specs/BankTransferSafe.tla) / [`BankTransferSafe.cfg`](../specs/BankTransferSafe.cfg)

### 3.1 排他ロック `lock` の導入

新しく変数 `lock \in {"none", "p1", "p2"}` を追加し、各プロセスは次の 4 段階を必ず踏みます：

```text
"acquire" ──(lock = "none" なら獲得)──▶ "read" ──▶ "write" ──▶ "release" ──(lock' = "none")──▶ "done"
```

- `AcquireLock(p)`: `lock = "none"`（誰も使っていない）のときだけ `lock' = p` にして中に入れる。
- `ReadStep(p)` / `WriteStep(p)` / `ReleaseLock(p)`: すべてガード条件に `lock = p` があるため、**ロックを持っていない他人は絶対に割り込めない**！

### 3.2 なぜ `WF_vars(...)`（弱公平性）がないと Liveness (`<>AllDone`) は失敗するの？

`BankTransferSafe.cfg` では、Safety（`INVARIANT`）だけでなく **Liveness（`PROPERTY EventuallyAllDone`＝「いつか必ず全員 `"done"` になる」）** も検証しています。

```tla
Spec == Init /\ [][Next]_vars /\ WF_vars(\E p \in Procs : Step(p))
```

ここで重要な疑問：**「なぜわざわざ `WF_vars(...)` を付けているの？」**
- TLA+ の `[][Next]_vars` は「何もしない（stuttering）ステップ」を許します。
- もし `WF_vars` がないと、「`p1` も `p2` も実行できるのに、OS のスケジューラが永遠にどちらにも CPU を割り当てず、永遠に State 1 のまま止まり続ける」という意地悪なシナリオが反例になってしまい、`<>AllDone` が偽になります！
- **`WF_vars(\E p \in Procs : Step(p))`** を付けることで、「実行できるプロセスがある限り、システムは永遠にサボらずいつか誰か 1 歩進める」という現実的な前提を表現でき、そのもとで **デッドロックもライブロックもなく全 17 状態から必ず `AllDone` に到達する** ことが TLC によって 0 秒で証明されます！

---

## 第 4 部：`TwoPhaseCommit.tla` の徹底解説（分散システム 2PC）

対象コード: [`specs/TwoPhaseCommit.tla`](../specs/TwoPhaseCommit.tla) / [`TwoPhaseCommit.cfg`](../specs/TwoPhaseCommit.cfg)

### 4.1 二相コミット（Two-Phase Commit / 2PC）って何？

複数のデータベースサーバー（**RM**: Resource Manager、`r1, r2, r3`）にまたがる処理（例：銀行 A から引き落として銀行 B に入金）で、**「全員成功（Commit）か、全員取り消し（Abort）のどちらか一方に必ず揃える」** ための分散プロトコルです。

```text
[Phase 1: 準備フェーズ]
  各 RM (r1, r2, r3) ──("Prepared" 送信)──▶ コーディネータ (TM)
  （※準備前に障害が起きた RM は自発的に "aborted" になってもよい）

[Phase 2: 決定フェーズ]
  ・全員から "Prepared" が届いたら ──▶ TM が "Commit" を放送 ──▶ 各 RM が "committed" に！
  ・まだ完了前ならいつでも         ──▶ TM が "Abort"  を放送 ──▶ 各 RM が "aborted" に！
```

### 4.2 TLA+ ならではの天才的モデル化：`msgs` を「集合」にする！

```tla
VARIABLES rmState, tmState, tmPrepared, msgs
```

普通のプログラムならネットワークを「FIFO キュー」で書きがちですが、現実のネットワークでは **パケットの遅延・順序逆転・重複到着・欠損** が起きます。
TLA+ では、ネットワークを単なる **「これまでに送信されたメッセージの集合 `msgs`」** としてモデル化します：
- 送信: `msgs' = msgs \cup {新しいメッセージ}`（集合に追加するだけ！）
- 受信: `メッセージ \in msgs`（集合にあれば、**いつでも・どの順でも・何回でも** 受信できる！）

これたった 2 行で、**遅延・順序逆転・重複受信という過酷な非同期ネットワークの全パターン** が自動的にテスト対象になります！

### 4.3 TLC が全 288 状態で確認している 2 つの絶対ルール

1. **`Consistent`**:
   ```tla
   Consistent ==
     \A r1, r2 \in RM : ~(rmState[r1] = "committed" /\ rmState[r2] = "aborted")
   ```
   「あるサーバー `r1` がコミットしたのに、別のサーバー `r2` がアボートした（データ不整合・スプリットブレイン）」という最悪の事態が、**全 288 状態のどこにも 1 つも存在しない**！
2. **`NoConflictingDecisions`**:
   ```tla
   NoConflictingDecisions ==
     ~([type |-> "Commit"] \in msgs /\ [type |-> "Abort"] \in msgs)
   ```
   `TMCommit` も `TMAbort` も `tmState = "init"` のときだけ実行でき、実行直後に `tmState' = "done"` に切り替わるため、TM が二枚舌（Commit と Abort の両方）を出すことは絶対に起きない！

> **実験してみよう！**
> 試しに `TMCommit` の 1 行 `tmPrepared = RM` を消したり、`TMAbort` の `tmState = "init"` を消して TLC を実行してみてください。一瞬で「スプリットブレインが起きる最短トレース」を TLC が見つけてくれます！

---

## 振り返りまとめ

- **TLA+ (TLC)** は「初期状態 `Init`」と「遷移ルール `Next`」から状態空間を全探索し、並行・分散システムのバグを**最短の反例トレース**で発見する。
- **`BankTransferBuggy.tla`**: ロックなしの 2 ステップ送金で「ロストアップデート（総額 20→25 円）」の 5 ステップ反例を自動発見。
- **`BankTransferSafe.tla`**: ロック＋弱公平性 `WF_vars` で、**Safety（総額保存）** と **Liveness（いつか必ず完了）** の両方を証明。
- **`TwoPhaseCommit.tla`**: ネットワークを「メッセージの集合 `msgs`」で表すことで、遅延・順序逆転を含む全 288 状態で一貫性（`Consistent`）を自動検証。
