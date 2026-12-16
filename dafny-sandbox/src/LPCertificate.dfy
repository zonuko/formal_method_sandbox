// ============================================================================
// LPCertificate.dfy — Lean 4 との直接比較：弱双対性と LP 最適性証明書チェッカー
// ============================================================================
// lean-sandbox/LeanSandbox/LPCertificate.lean と同じ
//   max cᵀx  s.t.  Ax ≤ b, x ≥ 0
// に対する「弱双対性」および「最適性証明書チェッカー」を Dafny + SMT (Z3) で証明する。
//
// ポイント：
//   - 和の順序交換 (∑_i ∑_j = ∑_j ∑_i) や単調性のような「帰納法が要る補題」は
//     人間が短い lemma でガイドする。
//   - 一方、実数/有理数の不等式変形や配列境界チェックは Z3 が全自動で片付けるため、
//     Lean 4 より圧倒的に少ない行数で証明できる！

function Sum(n: nat, f: nat -> real): real
  decreases n
{
  if n == 0 then 0.0 else Sum(n - 1, f) + f(n - 1)
}

function Dot(a: seq<real>, b: seq<real>): real
  requires |a| == |b|
{
  Sum(|a|, (j: nat) => if j < |a| then a[j] * b[j] else 0.0)
}

predicate ValidLP(A: seq<seq<real>>, b: seq<real>, c: seq<real>) {
  |A| == |b| &&
  forall i :: 0 <= i < |A| ==> |A[i]| == |c|
}

predicate IsPrimalFeasible(A: seq<seq<real>>, b: seq<real>, x: seq<real>)
  requires |A| == |b|
  requires forall i :: 0 <= i < |A| ==> |A[i]| == |x|
{
  (forall j :: 0 <= j < |x| ==> 0.0 <= x[j]) &&
  (forall i :: 0 <= i < |A| ==> Dot(A[i], x) <= b[i])
}

function ColDot(A: seq<seq<real>>, y: seq<real>, j: nat): real
  requires |A| == |y|
  requires forall i :: 0 <= i < |A| ==> j < |A[i]|
{
  Sum(|A|, (i: nat) => if i < |A| then y[i] * A[i][j] else 0.0)
}

predicate IsDualFeasible(A: seq<seq<real>>, c: seq<real>, y: seq<real>)
  requires |A| == |y|
  requires forall i :: 0 <= i < |A| ==> |A[i]| == |c|
{
  (forall i :: 0 <= i < |y| ==> 0.0 <= y[i]) &&
  (forall j :: 0 <= j < |c| ==> c[j] <= ColDot(A, y, j))
}

// --- 帰納法が必要な基本補題（Z3 に構造だけ教える） ---

lemma SumLe(n: nat, f: nat -> real, g: nat -> real)
  requires forall k: nat :: k < n ==> f(k) <= g(k)
  ensures Sum(n, f) <= Sum(n, g)
{
  if n > 0 {
    SumLe(n - 1, f, g);
  }
}

lemma SumCong(n: nat, f: nat -> real, g: nat -> real)
  requires forall k: nat :: k < n ==> f(k) == g(k)
  ensures Sum(n, f) == Sum(n, g)
{
  if n > 0 {
    SumCong(n - 1, f, g);
  }
}

lemma SumScaleLeft(n: nat, s: real, f: nat -> real)
  ensures s * Sum(n, f) == Sum(n, (k: nat) => s * f(k))
{
  if n > 0 {
    SumScaleLeft(n - 1, s, f);
  }
}

lemma SumScaleRight(n: nat, f: nat -> real, s: real)
  ensures Sum(n, f) * s == Sum(n, (k: nat) => f(k) * s)
{
  if n > 0 {
    SumScaleRight(n - 1, f, s);
  }
}

lemma SumAdd(n: nat, f: nat -> real, g: nat -> real)
  ensures Sum(n, f) + Sum(n, g) == Sum(n, (k: nat) => f(k) + g(k))
{
  if n > 0 {
    SumAdd(n - 1, f, g);
  }
}

lemma SumZero(n: nat)
  ensures Sum(n, (_: nat) => 0.0) == 0.0
{
  if n > 0 {
    SumZero(n - 1);
  }
}

// 二重和の順序交換: ∑_i ∑_j f(i, j) == ∑_j ∑_i f(i, j)
lemma SumComm(m: nat, n: nat, f: (nat, nat) -> real)
  ensures Sum(m, (i: nat) => Sum(n, (j: nat) => f(i, j))) ==
          Sum(n, (j: nat) => Sum(m, (i: nat) => f(i, j)))
{
  var rowSum := (i: nat) => Sum(n, (j: nat) => f(i, j));
  var colSumM := (j: nat) => Sum(m, (i: nat) => f(i, j));
  SumCong(m, (i: nat) => Sum(n, (j: nat) => f(i, j)), rowSum);
  SumCong(n, (j: nat) => Sum(m, (i: nat) => f(i, j)), colSumM);
  if m == 0 {
    SumZero(n);
    SumCong(n, (_: nat) => 0.0, colSumM);
  } else {
    var colSumPrev := (j: nat) => Sum(m - 1, (i: nat) => f(i, j));
    var lastRow := (j: nat) => f(m - 1, j);
    SumComm(m - 1, n, f);
    SumCong(m - 1, (i: nat) => Sum(n, (j: nat) => f(i, j)), rowSum);
    SumCong(n, (j: nat) => Sum(m - 1, (i: nat) => f(i, j)), colSumPrev);
    SumAdd(n, colSumPrev, lastRow);
    SumCong(n, (j: nat) => colSumPrev(j) + lastRow(j), colSumM);
  }
}

// --- 弱双対性 (Weak Duality): 任意の主実行可能 x と双対実行可能 y で cᵀx ≤ bᵀy ---

lemma WeakDuality(A: seq<seq<real>>, b: seq<real>, c: seq<real>, x: seq<real>, y: seq<real>)
  requires ValidLP(A, b, c)
  requires |x| == |c| && |y| == |b|
  requires IsPrimalFeasible(A, b, x)
  requires IsDualFeasible(A, c, y)
  ensures Dot(c, x) <= Dot(b, y)
{
  var m := |A|;
  var n := |c|;
  var f := (i: nat, j: nat) =>
    if i < m && j < n then y[i] * A[i][j] * x[j] else 0.0;

  // Step 1: cᵀx ≤ ∑_j (∑_i y_i A_{ij}) x_j
  SumLe(n,
    (j: nat) => if j < n then c[j] * x[j] else 0.0,
    (j: nat) => if j < n then ColDot(A, y, j) * x[j] else 0.0);

  // Step 2: ∑_j (∑_i y_i A_{ij}) x_j == ∑_j ∑_i y_i A_{ij} x_j
  forall j: nat | j < n
    ensures ColDot(A, y, j) * x[j] == Sum(m, (i: nat) => f(i, j))
  {
    var col := (i: nat) => if i < m then y[i] * A[i][j] else 0.0;
    SumCong(m, (i: nat) => if i < |A| then y[i] * A[i][j] else 0.0, col);
    SumScaleRight(m, col, x[j]);
    SumCong(m, (i: nat) => col(i) * x[j], (i: nat) => f(i, j));
  }
  SumCong(n, (j: nat) => if j < n then ColDot(A, y, j) * x[j] else 0.0, (j: nat) => Sum(m, (i: nat) => f(i, j)));

  // Step 3: 和の順序交換 ∑_j ∑_i == ∑_i ∑_j
  SumComm(m, n, f);

  // Step 4: ∑_i ∑_j y_i A_{ij} x_j == ∑_i y_i (A_i · x)
  forall i: nat | i < m
    ensures Sum(n, (j: nat) => f(i, j)) == y[i] * Dot(A[i], x)
  {
    var row := (j: nat) => if j < n then A[i][j] * x[j] else 0.0;
    SumCong(n, (j: nat) => if j < |A[i]| then A[i][j] * x[j] else 0.0, row);
    SumScaleLeft(n, y[i], row);
    SumCong(n, (j: nat) => f(i, j), (j: nat) => y[i] * row(j));
  }
  SumCong(m, (i: nat) => Sum(n, (j: nat) => f(i, j)), (i: nat) => if i < m then y[i] * Dot(A[i], x) else 0.0);

  // Step 5: ∑_i y_i (A_i · x) ≤ ∑_i y_i b_i == bᵀy
  SumLe(m,
    (i: nat) => if i < m then y[i] * Dot(A[i], x) else 0.0,
    (i: nat) => if i < m then b[i] * y[i] else 0.0);
}

// --- 実行可能な LP 最適性証明書チェッカー（Lean 4 の verifyCert に対応） ---

method CheckOptimalCert(
  A: seq<seq<real>>, b: seq<real>, c: seq<real>,
  x: seq<real>, y: seq<real>
) returns (ok: bool)
  requires ValidLP(A, b, c)
  requires |x| == |c| && |y| == |b|
  ensures ok ==>
    IsPrimalFeasible(A, b, x) &&
    IsDualFeasible(A, c, y) &&
    Dot(c, x) == Dot(b, y) &&
    // 大域的最適性：他のどんな実行可能解 x' も x に勝てない！
    (forall x' :: |x'| == |c| && IsPrimalFeasible(A, b, x') ==> Dot(c, x') <= Dot(c, x))
{
  // 1. x ≥ 0 のチェック
  for j := 0 to |x|
    invariant forall k :: 0 <= k < j ==> 0.0 <= x[k]
  {
    if x[j] < 0.0 { return false; }
  }
  // 2. Ax ≤ b のチェック
  for i := 0 to |A|
    invariant forall k :: 0 <= k < i ==> Dot(A[k], x) <= b[k]
  {
    if Dot(A[i], x) > b[i] { return false; }
  }
  // 3. y ≥ 0 のチェック
  for i := 0 to |y|
    invariant forall k :: 0 <= k < i ==> 0.0 <= y[k]
  {
    if y[i] < 0.0 { return false; }
  }
  // 4. Aᵀy ≥ c のチェック
  for j := 0 to |c|
    invariant forall k :: 0 <= k < j ==> c[k] <= ColDot(A, y, k)
  {
    if ColDot(A, y, j) < c[j] { return false; }
  }
  // 5. 強双対性 cᵀx == bᵀy のチェック
  if Dot(c, x) != Dot(b, y) {
    return false;
  }

  // 任意の x' に対する最適性を WeakDuality で一発証明！
  forall x' | |x'| == |c| && IsPrimalFeasible(A, b, x')
    ensures Dot(c, x') <= Dot(c, x)
  {
    WeakDuality(A, b, c, x', y);
  }
  return true;
}

method Main() {
  // Lean の lp1（パン屋さんの問題）とまったく同じ問題！
  // max 3x₁ + 2x₂  s.t.  x₁ + x₂ ≤ 4, 2x₁ + x₂ ≤ 5, x ≥ 0
  var A := [[1.0, 1.0], [2.0, 1.0]];
  var b := [4.0, 5.0];
  var c := [3.0, 2.0];

  var okValid := CheckOptimalCert(A, b, c, [1.0, 3.0], [1.0, 1.0]);
  print "Valid cert (x=[1,3], y=[1,1]): ", okValid, "\n";

  var okFake := CheckOptimalCert(A, b, c, [0.0, 0.0], [0.0, 0.0]);
  print "Fake  cert (x=[0,0], y=[0,0]): ", okFake, "\n";
}
