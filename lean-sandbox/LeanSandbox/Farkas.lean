import LeanSandbox.SimplexProof

/-!
# 二者択一の定理（Farkas の補題）の構成的証明と線形計画ソルバーの導出

Fourier–Motzkin 消去法を用いて、線形不等式系に関する二者択一の定理（Farkas の補題）を
**`Type` 宇宙上で完全に構成的に証明**（`farkasConstructive`）し、
その証明をそのまま呼び出すことで**強双対性および最適性／実行不能性／非有界性の証明付き
線形計画ソルバー (`solveLPByFarkas`)** を導出します。

## 構成
1. `Fin n → Rat` 上の有限和 (`sumFin`)・内積 (`dotFin`)・ベクトル連結 (`snocFin`, `appendFin`)
2. 追跡付き不等式 (`TrackedIneq`) と Fourier–Motzkin 消去ステップ
3. **Farkas の補題の構成的証明 (`farkasConstructive`)**（`Type` レベル、計算可能）
4. **強双対性と証明付き LP ソルバー (`solveLPByFarkas`)** の導出
5. `#eval` / `#guard` による実際の線形計画問題の求解デモ
-/

namespace Farkas

open Simplex

/-! ## 1. `Fin` 上の有限和・内積・ベクトル操作 -/

/-- `Fin n → Rat` の総和 `∑_{i : Fin n} f i` -/
def sumFin : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last _)

/-- `Fin n → Rat` の内積 `∑_{i : Fin n} a i * b i` -/
def dotFin {n : Nat} (a b : Fin n → Rat) : Rat :=
  sumFin (fun i => a i * b i)

/-- ベクトル末尾に 1 要素を追加する (`Fin n → Rat` と `Rat` から `Fin (n + 1) → Rat`) -/
def snocFin {n : Nat} (x : Fin n → Rat) (xn : Rat) (j : Fin (n + 1)) : Rat :=
  if h : j.val < n then x ⟨j.val, h⟩ else xn

/-- 2 つのベクトルを連結する (`Fin a → Rat` と `Fin b → Rat` から `Fin (a + b) → Rat`) -/
def appendFin {a b : Nat} (f : Fin a → Rat) (g : Fin b → Rat) (i : Fin (a + b)) : Rat :=
  if h : i.val < a then f ⟨i.val, h⟩ else g ⟨i.val - a, by omega⟩

theorem snocFin_castSucc {n : Nat} (x : Fin n → Rat) (xn : Rat) (i : Fin n) :
    snocFin x xn i.castSucc = x i := by
  simp [snocFin, i.isLt]

theorem snocFin_last {n : Nat} (x : Fin n → Rat) (xn : Rat) :
    snocFin x xn (Fin.last n) = xn := by
  simp [snocFin]

theorem sumFin_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem sumFin_zero {n : Nat} : sumFin (n := n) (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, ih, Rat.add_zero]

theorem sumFin_add {n : Nat} (f g : Fin n → Rat) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => simp only [sumFin]; grind
  | succ k ih =>
    simp only [sumFin, ih]
    grind

theorem sumFin_neg {n : Nat} (f : Fin n → Rat) :
    sumFin (fun i => -f i) = -sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    grind

theorem sumFin_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    grind

theorem sumFin_mul_right {n : Nat} (f : Fin n → Rat) (c : Rat) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    grind

theorem sumFin_nonneg {n : Nat} {f : Fin n → Rat} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin f := by
  induction n with
  | zero => exact Rat.le_refl
  | succ k ih =>
    simp only [sumFin]
    exact rat_add_nonneg (ih (fun i => hf i.castSucc)) (hf (Fin.last k))

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => exact Rat.le_refl
  | succ k ih =>
    simp only [sumFin]
    exact rat_add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Rat) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact sumFin_zero.symm
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← sumFin_add]

theorem sumFin_single {n : Nat} (k : Fin n) (f : Fin n → Rat) :
    sumFin (fun i => (if i = k then (1 : Rat) else 0) * f i) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [sumFin]
    by_cases hlast : k = Fin.last m
    · subst hlast
      have hprev : sumFin (fun i : Fin m =>
          (if i.castSucc = Fin.last m then (1 : Rat) else 0) * f i.castSucc) = 0 := by
        have hzero : ∀ i : Fin m,
            (if i.castSucc = Fin.last m then (1 : Rat) else 0) * f i.castSucc = 0 := by
          intro i
          have hne : i.castSucc ≠ Fin.last m := by
            intro h
            have hv := congrArg Fin.val h
            simp at hv
            omega
          simp [hne]
        rw [sumFin_congr hzero, sumFin_zero]
      rw [hprev, Rat.zero_add]
      simp
    · have hklt : k.val < m := by
        have := k.isLt
        have hne : k.val ≠ m := fun hv => hlast (Fin.ext hv)
        omega
      let k' : Fin m := ⟨k.val, hklt⟩
      have hk_eq : k = k'.castSucc := Fin.ext rfl
      have hlast_ne : Fin.last m ≠ k := Ne.symm hlast
      simp only [hlast_ne, ↓reduceIte, Rat.zero_mul, Rat.add_zero]
      have hcongr : ∀ i : Fin m,
          (if i.castSucc = k then (1 : Rat) else 0) * f i.castSucc =
          (if i = k' then (1 : Rat) else 0) * f i.castSucc := by
        intro i
        have hiff : i.castSucc = k ↔ i = k' := by
          rw [hk_eq]
          constructor
          · intro h
            have hv : i.val = k'.val := congrArg (fun x : Fin (m + 1) => x.val) h
            exact Fin.ext hv
          · intro h; rw [h]
        by_cases h : i = k'
        · rw [h, hk_eq]
          simp only [↓reduceIte]
        · have h' : ¬ (i.castSucc = k) := fun hc => h (hiff.mp hc)
          simp only [h, h', ↓reduceIte]
      rw [sumFin_congr hcongr, ih k' (fun i => f i.castSucc), ← hk_eq]

theorem sumFin_append {a b : Nat} (f : Fin a → Rat) (g : Fin b → Rat) :
    sumFin (appendFin f g) = sumFin f + sumFin g := by
  induction b with
  | zero =>
    simp only [sumFin, Rat.add_zero]
    apply sumFin_congr
    intro i
    simp [appendFin]
  | succ k ih =>
    change sumFin (fun i : Fin (a + k) => appendFin f g i.castSucc) +
        appendFin f g (Fin.last (a + k)) =
      sumFin f + (sumFin (fun j : Fin k => g j.castSucc) + g (Fin.last k))
    have hcast : (fun i : Fin (a + k) => appendFin f g i.castSucc) =
        appendFin f (fun j : Fin k => g j.castSucc) := by
      funext i
      unfold appendFin
      by_cases h : i.val < a
      · simp [h]
      · simp [h]
    have hlast : appendFin f g (Fin.last (a + k)) = g (Fin.last k) := by
      unfold appendFin
      have hnot : ¬ (a + k < a) := by omega
      simp only [Fin.val_last, hnot, ↓reduceDIte]
      congr 1
      apply Fin.ext
      simp
    rw [hcast, hlast, ih (fun j => g j.castSucc)]
    grind

theorem dotFin_snoc {n : Nat} (a : Fin (n + 1) → Rat) (x : Fin n → Rat) (xn : Rat) :
    dotFin a (snocFin x xn) = dotFin (fun i => a i.castSucc) x + a (Fin.last n) * xn := by
  unfold dotFin
  simp only [sumFin, snocFin_last]
  congr 1
  apply sumFin_congr
  intro i
  rw [snocFin_castSucc]

theorem dotFin_comm {n : Nat} (a b : Fin n → Rat) : dotFin a b = dotFin b a :=
  sumFin_congr (fun i => Rat.mul_comm (a i) (b i))

theorem dotFin_add_right {n : Nat} (a x y : Fin n → Rat) :
    dotFin a (fun j => x j + y j) = dotFin a x + dotFin a y := by
  unfold dotFin
  rw [← sumFin_add]
  apply sumFin_congr
  intro j; grind

theorem dotFin_scale_right {n : Nat} (a x : Fin n → Rat) (t : Rat) :
    dotFin a (fun j => t * x j) = t * dotFin a x := by
  unfold dotFin
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro j; grind

theorem dotFin_append {a b : Nat} (f1 f2 : Fin a → Rat) (g1 g2 : Fin b → Rat) :
    dotFin (appendFin f1 g1) (appendFin f2 g2) = dotFin f1 f2 + dotFin g1 g2 := by
  unfold dotFin
  have heq : (fun i : Fin (a + b) => appendFin f1 g1 i * appendFin f2 g2 i) =
      appendFin (fun i => f1 i * f2 i) (fun j => g1 j * g2 j) := by
    funext i
    unfold appendFin
    by_cases h : i.val < a <;> simp [h]
  rw [heq, sumFin_append]

/-! ## 2. 追跡付き不等式と Fourier–Motzkin 消去法 -/

/-- 線形不等式系 `A x ≤ b` の充足述語 -/
def SatisfiesSys {m n : Nat} (A : Fin m → Fin n → Rat) (b : Fin m → Rat)
    (x : Fin n → Rat) : Prop :=
  ∀ i : Fin m, dotFin (A i) x ≤ b i

/--
元の不等式系 `(A, b)`（`m` 本、`nOrig` 変数）から導出された、
残り `n` 変数の不等式と、その導出に使った非負線形結合の証明書 `cert`。
-/
structure TrackedIneq (m n : Nat) where
  coeffs : Fin n → Rat
  rhs : Rat
  cert : Fin m → Rat

/--
追跡付き不等式 `e`（残り `n` 変数）が元の不等式系 `(A, b)`（`nOrig` 変数）の
妥当な非負線形結合であることを表す不変条件:
- `cert ≥ 0`
- `j < n` の列は `∑_i cert i * A i j = e.coeffs j`
- すでに消去済みの列 `n ≤ j < nOrig` は `∑_i cert i * A i j = 0`
- 右辺は `∑_i cert i * b i = e.rhs`
-/
structure ValidIneq {m nOrig n : Nat} (hle : n ≤ nOrig)
    (A : Fin m → Fin nOrig → Rat) (b : Fin m → Rat) (e : TrackedIneq m n) : Prop where
  cert_nonneg : ∀ i : Fin m, 0 ≤ e.cert i
  coeffs_eq : ∀ j : Fin n,
    sumFin (fun i => e.cert i * A i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩) = e.coeffs j
  elim_zero : ∀ j : Fin nOrig, n ≤ j.val →
    sumFin (fun i => e.cert i * A i j) = 0
  rhs_eq : sumFin (fun i => e.cert i * b i) = e.rhs

/-- 追跡付き不等式を `x : Fin n → Rat` が満たす -/
def SatIneq {m n : Nat} (e : TrackedIneq m n) (x : Fin n → Rat) : Prop :=
  dotFin e.coeffs x ≤ e.rhs

/-- 不等式を正の定数 `c` で割る（`c > 0`） -/
def scaleIneq {m n : Nat} (c : Rat) (e : TrackedIneq m n) : TrackedIneq m n where
  coeffs := fun j => e.coeffs j / c
  rhs := e.rhs / c
  cert := fun i => e.cert i / c

theorem scaleIneq_valid {m nOrig n : Nat} {hle : n ≤ nOrig}
    {A : Fin m → Fin nOrig → Rat} {b : Fin m → Rat} {e : TrackedIneq m n}
    (hv : ValidIneq hle A b e) {c : Rat} (hc : 0 < c) :
    ValidIneq hle A b (scaleIneq c e) where
  cert_nonneg := fun i => rat_div_nonneg (hv.cert_nonneg i) hc
  coeffs_eq := fun j => by
    have hmul : (fun i => (e.cert i / c) * A i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩) =
        fun i => c⁻¹ * (e.cert i * A i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩) := by
      funext i; rw [Rat.div_def]; grind
    dsimp only [scaleIneq]
    rw [hmul, sumFin_mul_left, hv.coeffs_eq j, Rat.div_def, Rat.mul_comm]
  elim_zero := fun j hj => by
    have hmul : (fun i => (e.cert i / c) * A i j) =
        fun i => c⁻¹ * (e.cert i * A i j) := by
      funext i; rw [Rat.div_def]; grind
    dsimp only [scaleIneq]
    rw [hmul, sumFin_mul_left, hv.elim_zero j hj, Rat.mul_zero]
  rhs_eq := by
    have hmul : (fun i => (e.cert i / c) * b i) = fun i => c⁻¹ * (e.cert i * b i) := by
      funext i; rw [Rat.div_def]; grind
    dsimp only [scaleIneq]
    rw [hmul, sumFin_mul_left, hv.rhs_eq, Rat.div_def, Rat.mul_comm]

/-- 末尾の係数 `a = 0` の不等式から末尾変数を落とす -/
def dropLastIneq {m n : Nat} (e : TrackedIneq m (n + 1)) : TrackedIneq m n where
  coeffs := fun j => e.coeffs j.castSucc
  rhs := e.rhs
  cert := e.cert

theorem dropLastIneq_valid {m nOrig n : Nat} {hle : n + 1 ≤ nOrig}
    {A : Fin m → Fin nOrig → Rat} {b : Fin m → Rat} {e : TrackedIneq m (n + 1)}
    (hv : ValidIneq hle A b e) (hzero : e.coeffs (Fin.last n) = 0) :
    ValidIneq (Nat.le_of_succ_le hle) A b (dropLastIneq e) where
  cert_nonneg := hv.cert_nonneg
  coeffs_eq := fun j => hv.coeffs_eq j.castSucc
  elim_zero := fun j hj => by
    by_cases hjn : j.val = n
    · dsimp only [dropLastIneq]
      have hj_eq : j = ⟨(Fin.last n).val, Nat.lt_of_lt_of_le (Fin.last n).isLt hle⟩ :=
        Fin.ext (by simp [hjn])
      rw [hj_eq, hv.coeffs_eq (Fin.last n), hzero]
    · exact hv.elim_zero j (by omega)
  rhs_eq := hv.rhs_eq

/-- 正規化済みの上界 `u`（末尾係数 `= 1`）と下界 `l`（末尾係数 `= -1`）を足して末尾変数を消去する -/
def combinePosNeg {m n : Nat} (u l : TrackedIneq m (n + 1)) : TrackedIneq m n where
  coeffs := fun j => u.coeffs j.castSucc + l.coeffs j.castSucc
  rhs := u.rhs + l.rhs
  cert := fun i => u.cert i + l.cert i

theorem combinePosNeg_valid {m nOrig n : Nat} {hle : n + 1 ≤ nOrig}
    {A : Fin m → Fin nOrig → Rat} {b : Fin m → Rat}
    {u l : TrackedIneq m (n + 1)}
    (hu : ValidIneq hle A b u) (hl : ValidIneq hle A b l)
    (hu1 : u.coeffs (Fin.last n) = 1) (hl1 : l.coeffs (Fin.last n) = -1) :
    ValidIneq (Nat.le_of_succ_le hle) A b (combinePosNeg u l) where
  cert_nonneg := fun i => rat_add_nonneg (hu.cert_nonneg i) (hl.cert_nonneg i)
  coeffs_eq := fun j => by
    dsimp only [combinePosNeg]
    have hsplit : (fun i => (u.cert i + l.cert i) * A i ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hle)⟩) =
        fun i => u.cert i * A i ⟨j.castSucc.val, Nat.lt_of_lt_of_le j.castSucc.isLt hle⟩ +
                 l.cert i * A i ⟨j.castSucc.val, Nat.lt_of_lt_of_le j.castSucc.isLt hle⟩ := by
      funext i; grind
    rw [hsplit, sumFin_add, hu.coeffs_eq j.castSucc, hl.coeffs_eq j.castSucc]
  elim_zero := fun j hj => by
    dsimp only [combinePosNeg]
    have hsplit : (fun i => (u.cert i + l.cert i) * A i j) =
        fun i => u.cert i * A i j + l.cert i * A i j := by
      funext i; grind
    rw [hsplit, sumFin_add]
    by_cases hjn : j.val = n
    · have hj_eq : j = ⟨(Fin.last n).val, Nat.lt_of_lt_of_le (Fin.last n).isLt hle⟩ :=
        Fin.ext (by simp [hjn])
      rw [hj_eq, hu.coeffs_eq (Fin.last n), hl.coeffs_eq (Fin.last n), hu1, hl1]
      grind
    · rw [hu.elim_zero j (by omega), hl.elim_zero j (by omega), Rat.add_zero]
  rhs_eq := by
    dsimp only [combinePosNeg]
    have hsplit : (fun i => (u.cert i + l.cert i) * b i) =
        fun i => u.cert i * b i + l.cert i * b i := by
      funext i; grind
    rw [hsplit, sumFin_add, hu.rhs_eq, hl.rhs_eq]

/-- 不等式リストを末尾変数の係数符号で `(zeros, posNorm, negNorm)` に分類・正規化する -/
def partitionAndNorm {m n : Nat} : List (TrackedIneq m (n + 1)) →
    List (TrackedIneq m n) × List (TrackedIneq m (n + 1)) × List (TrackedIneq m (n + 1))
  | [] => ([], [], [])
  | e :: es =>
    let (zs, ps, ns) := partitionAndNorm es
    let a := e.coeffs (Fin.last n)
    if a > 0 then
      (zs, scaleIneq a e :: ps, ns)
    else if a < 0 then
      (zs, ps, scaleIneq (-a) e :: ns)
    else
      (dropLastIneq e :: zs, ps, ns)

/-- 全ペアの合成リスト `[combinePosNeg u l | u ∈ ps, l ∈ ns]` -/
def combineAll {m n : Nat} (ps ns : List (TrackedIneq m (n + 1))) : List (TrackedIneq m n) :=
  ps.flatMap fun u => ns.map fun l => combinePosNeg u l

/-- リストの最小値（非空リストの上界たちから下限を選ぶ） -/
def listMin (x : Rat) : List Rat → Rat
  | [] => x
  | y :: ys => listMin (if y < x then y else x) ys

/-- リストの最大値（非空リストの下界たちから上限を選ぶ） -/
def listMax (x : Rat) : List Rat → Rat
  | [] => x
  | y :: ys => listMax (if x < y then y else x) ys

theorem listMin_le_self (x : Rat) (xs : List Rat) : listMin x xs ≤ x := by
  induction xs generalizing x with
  | nil => exact Rat.le_refl
  | cons y ys ih =>
    simp only [listMin]
    by_cases h : y < x
    · simp only [h, ↓reduceIte]
      exact Rat.le_trans (ih y) (Rat.le_of_lt h)
    · simp only [h, ↓reduceIte]
      exact ih x

theorem listMin_le_mem {x : Rat} {xs : List Rat} {z : Rat} (hz : z ∈ xs) :
    listMin x xs ≤ z := by
  induction xs generalizing x with
  | nil => contradiction
  | cons y ys ih =>
    simp only [listMin]
    cases hz with
    | head =>
      by_cases h : z < x
      · simp only [h, ↓reduceIte]; exact listMin_le_self z ys
      · simp only [h, ↓reduceIte]
        exact Rat.le_trans (listMin_le_self x ys) (rat_le_of_not_lt h)
    | tail _ hmem =>
      exact ih hmem

theorem le_listMax_self (x : Rat) (xs : List Rat) : x ≤ listMax x xs := by
  induction xs generalizing x with
  | nil => exact Rat.le_refl
  | cons y ys ih =>
    simp only [listMax]
    by_cases h : x < y
    · simp only [h, ↓reduceIte]
      exact Rat.le_trans (Rat.le_of_lt h) (ih y)
    · simp only [h, ↓reduceIte]
      exact ih x

theorem mem_le_listMax {x : Rat} {xs : List Rat} {z : Rat} (hz : z ∈ xs) :
    z ≤ listMax x xs := by
  induction xs generalizing x with
  | nil => contradiction
  | cons y ys ih =>
    simp only [listMax]
    cases hz with
    | head =>
      by_cases h : x < z
      · simp only [h, ↓reduceIte]; exact le_listMax_self z ys
      · simp only [h, ↓reduceIte]
        exact Rat.le_trans (rat_le_of_not_lt h) (le_listMax_self x ys)
    | tail _ hmem =>
      exact ih hmem

theorem listMax_le {x u : Rat} {xs : List Rat} (hx : x ≤ u) (hxs : ∀ z ∈ xs, z ≤ u) :
    listMax x xs ≤ u := by
  induction xs generalizing x with
  | nil => exact hx
  | cons y ys ih =>
    simp only [listMax]
    have hy : y ≤ u := hxs y List.mem_cons_self
    have hys : ∀ z ∈ ys, z ≤ u := fun z hz => hxs z (List.mem_cons_of_mem y hz)
    by_cases h : x < y
    · simp only [h, ↓reduceIte]; exact ih hy hys
    · simp only [h, ↓reduceIte]; exact ih hx hys

/-- `partitionAndNorm` の健全性補題 -/
theorem partitionAndNorm_spec {m nOrig n : Nat} {hle : n + 1 ≤ nOrig}
    {A : Fin m → Fin nOrig → Rat} {b : Fin m → Rat}
    (es : List (TrackedIneq m (n + 1)))
    (hall : ∀ e ∈ es, ValidIneq hle A b e) :
    let (zs, ps, ns) := partitionAndNorm es
    (∀ e ∈ zs, ValidIneq (Nat.le_of_succ_le hle) A b e) ∧
    (∀ u ∈ ps, ValidIneq hle A b u ∧ u.coeffs (Fin.last n) = 1) ∧
    (∀ l ∈ ns, ValidIneq hle A b l ∧ l.coeffs (Fin.last n) = -1) ∧
    (∀ x : Fin n → Rat, ∀ xn : Rat,
      (∀ e ∈ zs, SatIneq e x) →
      (∀ u ∈ ps, SatIneq u (snocFin x xn)) →
      (∀ l ∈ ns, SatIneq l (snocFin x xn)) →
      ∀ e ∈ es, SatIneq e (snocFin x xn)) := by
  induction es with
  | nil =>
    simp only [partitionAndNorm]
    refine ⟨by simp, by simp, by simp, fun _ _ _ _ _ _ h => nomatch h⟩
  | cons e rest ih =>
    have hev : ValidIneq hle A b e := hall e List.mem_cons_self
    have hrest : ∀ e' ∈ rest, ValidIneq hle A b e' :=
      fun e' h => hall e' (List.mem_cons_of_mem e h)
    have hih := ih hrest
    rcases hp : partitionAndNorm rest with ⟨zs, ps, ns⟩
    rw [hp] at hih
    rcases hih with ⟨hzs, hps, hns, hsat_rest⟩
    simp only [partitionAndNorm, hp]
    let a := e.coeffs (Fin.last n)
    change match (if a > 0 then (zs, scaleIneq a e :: ps, ns)
                  else if a < 0 then (zs, ps, scaleIneq (-a) e :: ns)
                  else (dropLastIneq e :: zs, ps, ns)) with
      | (zs', ps', ns') =>
        (∀ e ∈ zs', ValidIneq (Nat.le_of_succ_le hle) A b e) ∧
        (∀ u ∈ ps', ValidIneq hle A b u ∧ u.coeffs (Fin.last n) = 1) ∧
        (∀ l ∈ ns', ValidIneq hle A b l ∧ l.coeffs (Fin.last n) = -1) ∧
        (∀ x : Fin n → Rat, ∀ xn : Rat,
          (∀ e ∈ zs', SatIneq e x) →
          (∀ u ∈ ps', SatIneq u (snocFin x xn)) →
          (∀ l ∈ ns', SatIneq l (snocFin x xn)) →
          ∀ e' ∈ e :: rest, SatIneq e' (snocFin x xn))
    by_cases hpos : a > 0
    · simp only [hpos, ↓reduceIte]
      have ha_ne : a ≠ 0 := rat_ne_of_gt hpos
      have hsc_val : ValidIneq hle A b (scaleIneq a e) := scaleIneq_valid hev hpos
      have hsc_last : (scaleIneq a e).coeffs (Fin.last n) = 1 := by
        dsimp only [scaleIneq]; exact rat_div_self ha_ne
      refine ⟨hzs, ?_, hns, ?_⟩
      · intro u hu
        cases hu with
        | head => exact ⟨hsc_val, hsc_last⟩
        | tail _ hm => exact hps u hm
      · intro x xn hsz hsp hsn e' he'
        cases he' with
        | head =>
          have hsat_sc : SatIneq (scaleIneq a e) (snocFin x xn) := hsp _ List.mem_cons_self
          unfold SatIneq at hsat_sc ⊢
          have hdot_sc : dotFin (scaleIneq a e).coeffs (snocFin x xn) =
              dotFin e.coeffs (snocFin x xn) / a := by
            unfold dotFin scaleIneq
            have hm : (fun j => (e.coeffs j / a) * snocFin x xn j) =
                fun j => a⁻¹ * (e.coeffs j * snocFin x xn j) := by
              funext j; rw [Rat.div_def]; grind
            rw [hm, sumFin_mul_left, Rat.div_def, Rat.mul_comm]
          rw [hdot_sc] at hsat_sc
          have hmul := Rat.mul_le_mul_of_nonneg_right hsat_sc (Rat.le_of_lt hpos)
          dsimp only [scaleIneq] at hmul
          rw [rat_div_mul_cancel ha_ne, rat_div_mul_cancel ha_ne] at hmul
          exact hmul
        | tail _ hm =>
          exact hsat_rest x xn hsz (fun u hu => hsp u (List.mem_cons_of_mem _ hu)) hsn e' hm
    · by_cases hneg : a < 0
      · simp only [hpos, hneg, ↓reduceIte]
        have hma_pos : 0 < -a := rat_neg_pos hneg
        have hma_ne : -a ≠ 0 := rat_ne_of_gt hma_pos
        have hsc_val : ValidIneq hle A b (scaleIneq (-a) e) := scaleIneq_valid hev hma_pos
        have hsc_last : (scaleIneq (-a) e).coeffs (Fin.last n) = -1 := by
          dsimp only [scaleIneq]
          have : a / (-a) = -((-a) / (-a)) := by rw [Rat.div_def, Rat.div_def]; grind
          rw [this, rat_div_self hma_ne]
        refine ⟨hzs, hps, ?_, ?_⟩
        · intro l hl
          cases hl with
          | head => exact ⟨hsc_val, hsc_last⟩
          | tail _ hm => exact hns l hm
        · intro x xn hsz hsp hsn e' he'
          cases he' with
          | head =>
            have hsat_sc : SatIneq (scaleIneq (-a) e) (snocFin x xn) := hsn _ List.mem_cons_self
            unfold SatIneq at hsat_sc ⊢
            have hdot_sc : dotFin (scaleIneq (-a) e).coeffs (snocFin x xn) =
                dotFin e.coeffs (snocFin x xn) / (-a) := by
              unfold dotFin scaleIneq
              have hm : (fun j => (e.coeffs j / (-a)) * snocFin x xn j) =
                  fun j => (-a)⁻¹ * (e.coeffs j * snocFin x xn j) := by
                funext j; rw [Rat.div_def]; grind
              rw [hm, sumFin_mul_left, Rat.div_def, Rat.mul_comm]
            rw [hdot_sc] at hsat_sc
            have hmul := Rat.mul_le_mul_of_nonneg_right hsat_sc (Rat.le_of_lt hma_pos)
            dsimp only [scaleIneq] at hmul
            rw [rat_div_mul_cancel hma_ne, rat_div_mul_cancel hma_ne] at hmul
            exact hmul
          | tail _ hm =>
            exact hsat_rest x xn hsz hsp (fun l hl => hsn l (List.mem_cons_of_mem _ hl)) e' hm
      · simp only [hpos, hneg, ↓reduceIte]
        have ha0 : a = 0 := rat_le_antisymm (rat_le_of_not_lt hpos) (rat_le_of_not_lt hneg)
        have hdrop_val : ValidIneq (Nat.le_of_succ_le hle) A b (dropLastIneq e) :=
          dropLastIneq_valid hev ha0
        refine ⟨?_, hps, hns, ?_⟩
        · intro z hz
          cases hz with
          | head => exact hdrop_val
          | tail _ hm => exact hzs z hm
        · intro x xn hsz hsp hsn e' he'
          cases he' with
          | head =>
            have hsat_z : SatIneq (dropLastIneq e) x := hsz _ List.mem_cons_self
            unfold SatIneq dropLastIneq at hsat_z
            unfold SatIneq
            dsimp only [a] at ha0
            rw [dotFin_snoc, ha0, Rat.zero_mul, Rat.add_zero]
            exact hsat_z
          | tail _ hm =>
            exact hsat_rest x xn (fun z hz => hsz z (List.mem_cons_of_mem _ hz)) hsp hsn e' hm

/-! ## 3. Farkas の補題（二者択一の定理）の完全構成的証明 -/

/-- 追跡付き不等式リストに対する決定結果（`Type` 宇宙、実行可能かつ証明付き） -/
inductive FMResult {m nOrig n : Nat} (A : Fin m → Fin nOrig → Rat) (b : Fin m → Rat)
    (es : List (TrackedIneq m n)) : Type where
  | sat (x : Fin n → Rat) (hx : ∀ e ∈ es, SatIneq e x)
  | unsat (y : Fin m → Rat)
      (hy_nn : ∀ i, 0 ≤ y i)
      (hy_A : ∀ j : Fin nOrig, sumFin (fun i => y i * A i j) = 0)
      (hy_b : sumFin (fun i => y i * b i) < 0)

/-- 0 変数ケース: `rhs < 0` なる不等式を探して反証するか、空ベクトル `Fin.elim0` を返す -/
def solveZeroVars {m nOrig : Nat} (hle : 0 ≤ nOrig)
    (A : Fin m → Fin nOrig → Rat) (b : Fin m → Rat)
    (es : List (TrackedIneq m 0))
    (hall : ∀ e ∈ es, ValidIneq hle A b e) : FMResult A b es :=
  match es with
  | [] => .sat Fin.elim0 (fun _ h => nomatch h)
  | e :: rest =>
    if hneg : e.rhs < 0 then
      let hv := hall e List.mem_cons_self
      .unsat e.cert hv.cert_nonneg
        (fun j => hv.elim_zero j (Nat.zero_le _))
        (by rw [hv.rhs_eq]; exact hneg)
    else
      match solveZeroVars hle A b rest (fun e' h => hall e' (List.mem_cons_of_mem e h)) with
      | .unsat y hnn hA hb => .unsat y hnn hA hb
      | .sat x hx =>
        .sat x (fun e' he' => by
          cases he' with
          | head =>
            unfold SatIneq dotFin
            simp only [sumFin]
            exact rat_le_of_not_lt hneg
          | tail _ hm => exact hx e' hm)

/-- 下界リストと上界リストから区間内の 1 点を選択する -/
def chooseBetween (lowers uppers : List Rat) : Rat :=
  match lowers with
  | l0 :: ls => listMax l0 ls
  | [] =>
    match uppers with
    | u0 :: us => listMin u0 us
    | [] => 0

theorem chooseBetween_spec {lowers uppers : List Rat}
    (hle : ∀ l ∈ lowers, ∀ u ∈ uppers, l ≤ u) :
    (∀ l ∈ lowers, l ≤ chooseBetween lowers uppers) ∧
    (∀ u ∈ uppers, chooseBetween lowers uppers ≤ u) := by
  cases lowers with
  | cons l0 ls =>
    dsimp only [chooseBetween]
    constructor
    · intro l hl
      cases hl with
      | head => exact le_listMax_self l0 ls
      | tail _ hm => exact mem_le_listMax hm
    · intro u hu
      exact listMax_le (hle l0 List.mem_cons_self u hu)
        (fun z hz => hle z (List.mem_cons_of_mem l0 hz) u hu)
  | nil =>
    cases uppers with
    | nil =>
      constructor
      · intro _ h; nomatch h
      · intro _ h; nomatch h
    | cons u0 us =>
      dsimp only [chooseBetween]
      constructor
      · intro _ h; nomatch h
      · intro u hu
        cases hu with
        | head => exact listMin_le_self u0 us
        | tail _ hm => exact listMin_le_mem hm

/--
Fourier–Motzkin 消去法の再帰本体（変数数 `n` に関する完全構成的帰納法）。
`Type` 宇宙の `FMResult` を返すため、そのまま実行可能なアルゴリズムになる。
-/
def fourierMotzkin {m nOrig : Nat} : (n : Nat) → (hle : n ≤ nOrig) →
    (A : Fin m → Fin nOrig → Rat) → (b : Fin m → Rat) →
    (es : List (TrackedIneq m n)) →
    (∀ e ∈ es, ValidIneq hle A b e) →
    FMResult A b es
  | 0, hle, A, b, es, hall => solveZeroVars hle A b es hall
  | n + 1, hle, A, b, es, hall =>
    let part := partitionAndNorm es
    let zs := part.1
    let ps := part.2.1
    let ns := part.2.2
    let nextEs := zs ++ combineAll ps ns
    have hspec := partitionAndNorm_spec es hall
    have hnext_valid : ∀ e ∈ nextEs, ValidIneq (Nat.le_of_succ_le hle) A b e := by
      rcases hspec with ⟨hzs, hps, hns, _⟩
      intro e he
      rw [List.mem_append] at he
      rcases he with hz | hc
      · exact hzs e hz
      · unfold combineAll at hc
        rw [List.mem_flatMap] at hc
        rcases hc with ⟨u, hu, hmap⟩
        rw [List.mem_map] at hmap
        rcases hmap with ⟨l, hl, rfl⟩
        exact combinePosNeg_valid (hps u hu).1 (hns l hl).1 (hps u hu).2 (hns l hl).2
    match fourierMotzkin n (Nat.le_of_succ_le hle) A b nextEs hnext_valid with
    | .unsat y hnn hA hb => .unsat y hnn hA hb
    | .sat x hx =>
      let upper (u : TrackedIneq m (n + 1)) : Rat :=
        u.rhs - dotFin (fun j => u.coeffs j.castSucc) x
      let lower (l : TrackedIneq m (n + 1)) : Rat :=
        dotFin (fun j => l.coeffs j.castSucc) x - l.rhs
      have hl_le_u : ∀ l ∈ ns.map lower, ∀ u ∈ ps.map upper, l ≤ u := by
        intro lv hlv uv huv
        rw [List.mem_map] at hlv huv
        rcases hlv with ⟨l, hl, rfl⟩
        rcases huv with ⟨u, hu, rfl⟩
        have hmem : combinePosNeg u l ∈ nextEs := by
          apply List.mem_append_right
          unfold combineAll
          rw [List.mem_flatMap]
          refine ⟨u, hu, ?_⟩
          rw [List.mem_map]
          exact ⟨l, hl, rfl⟩
        have hsat := hx (combinePosNeg u l) hmem
        unfold SatIneq combinePosNeg dotFin at hsat
        have hsplit : sumFin (fun j => (u.coeffs j.castSucc + l.coeffs j.castSucc) * x j) =
            dotFin (fun j => u.coeffs j.castSucc) x + dotFin (fun j => l.coeffs j.castSucc) x := by
          unfold dotFin
          rw [← sumFin_add]
          apply sumFin_congr; intro j; grind
        rw [hsplit] at hsat
        have hsub : 0 ≤ (u.rhs - dotFin (fun j => u.coeffs j.castSucc) x) -
            (dotFin (fun j => l.coeffs j.castSucc) x - l.rhs) := by
          have heq : (u.rhs - dotFin (fun j => u.coeffs j.castSucc) x) -
              (dotFin (fun j => l.coeffs j.castSucc) x - l.rhs) =
              (u.rhs + l.rhs) -
              (dotFin (fun j => u.coeffs j.castSucc) x + dotFin (fun j => l.coeffs j.castSucc) x) := by
            grind
          rw [heq]
          exact rat_sub_nonneg.mpr hsat
        exact rat_sub_nonneg.mp hsub
      let xn : Rat := chooseBetween (ns.map lower) (ps.map upper)
      have ⟨hxn_lower, hxn_upper⟩ := chooseBetween_spec hl_le_u
      .sat (snocFin x xn) (by
        rcases hspec with ⟨_, hps, hns, hsat_es⟩
        apply hsat_es x xn
        · intro z hz; exact hx z (List.mem_append_left _ hz)
        · intro u hu
          unfold SatIneq
          rw [dotFin_snoc, (hps u hu).2, Rat.one_mul]
          have hle_u := hxn_upper (upper u) (List.mem_map_of_mem hu)
          have hsub : 0 ≤ u.rhs - (dotFin (fun j => u.coeffs j.castSucc) x + xn) := by
            have heq : u.rhs - (dotFin (fun j => u.coeffs j.castSucc) x + xn) = upper u - xn := by
              dsimp only [upper]; grind
            rw [heq]; exact rat_sub_nonneg.mpr hle_u
          exact rat_sub_nonneg.mp hsub
        · intro l hl
          unfold SatIneq
          rw [dotFin_snoc, (hns l hl).2]
          have hge_l := hxn_lower (lower l) (List.mem_map_of_mem hl)
          have hsub : 0 ≤ l.rhs - (dotFin (fun j => l.coeffs j.castSucc) x + (-1 : Rat) * xn) := by
            have heq : l.rhs - (dotFin (fun j => l.coeffs j.castSucc) x + (-1 : Rat) * xn) =
                xn - lower l := by
              dsimp only [lower]; grind
            rw [heq]; exact rat_sub_nonneg.mpr hge_l
          exact rat_sub_nonneg.mp hsub)

/--
**Farkas の補題（二者択一の定理）の型レベル結果**:
任意の `A : Fin m → Fin n → Rat`, `b : Fin m → Rat` に対して、
- `A x ≤ b` を満たす具体的な解 `x`、または
- `y ≥ 0`, `yᵀ A = 0`, `yᵀ b < 0` を満たす具体的な非実行可能性証明書 `y`
のいずれか一方を**実際に計算して証明付きで返す**。
-/
inductive FarkasResult {m n : Nat} (A : Fin m → Fin n → Rat) (b : Fin m → Rat) : Type where
  | feasible (x : Fin n → Rat) (hx : SatisfiesSys A b x)
  | infeasible (y : Fin m → Rat)
      (hy_nn : ∀ i, 0 ≤ y i)
      (hy_A : ∀ j : Fin n, sumFin (fun i => y i * A i j) = 0)
      (hy_b : sumFin (fun i => y i * b i) < 0)

/-- 初期の追跡付き不等式リスト（各 `i : Fin m` に単位ベクトル `e_i` を割り当てる） -/
def initTrackedIneqs {m n : Nat} (A : Fin m → Fin n → Rat) (b : Fin m → Rat) :
    List (TrackedIneq m n) :=
  (List.finRange m).map fun i => {
    coeffs := A i
    rhs := b i
    cert := fun k => if k = i then 1 else 0
  }

/--
**二者択一の定理（Farkas の補題）の完全構成的証明**:
Fourier–Motzkin 消去法を実行し、解または Farkas 反証証明書を型安全に構成して返す。
-/
def farkasConstructive {m n : Nat} (A : Fin m → Fin n → Rat) (b : Fin m → Rat) :
    FarkasResult A b :=
  let initEs := initTrackedIneqs A b
  have hinit_valid : ∀ e ∈ initEs, ValidIneq (Nat.le_refl n) A b e := by
    intro e he
    unfold initEs initTrackedIneqs at he
    rw [List.mem_map] at he
    rcases he with ⟨i, _, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      by_cases hki : k = i
      · simp only [hki, ↓reduceIte]; decide
      · simp only [hki, ↓reduceIte]; exact Rat.le_refl
    · intro j
      exact sumFin_single i (fun k => A k j)
    · intro j hj
      omega
    · exact sumFin_single i b
  match fourierMotzkin n (Nat.le_refl n) A b initEs hinit_valid with
  | .unsat y hnn hA hb => .infeasible y hnn hA hb
  | .sat x hx =>
    .feasible x (fun i => by
      have hmem : { coeffs := A i, rhs := b i, cert := fun k => if k = i then 1 else 0 } ∈ initEs := by
        unfold initEs initTrackedIneqs
        rw [List.mem_map]
        exact ⟨i, List.mem_finRange i, rfl⟩
      exact hx _ hmem)

/-- 二者択一の排他性: 解 `x` と Farkas 証明書 `y` が同時に存在することはない -/
theorem farkas_exclusive {m n : Nat} {A : Fin m → Fin n → Rat} {b : Fin m → Rat}
    {x : Fin n → Rat} (hx : SatisfiesSys A b x)
    {y : Fin m → Rat} (hy_nn : ∀ i, 0 ≤ y i)
    (hy_A : ∀ j : Fin n, sumFin (fun i => y i * A i j) = 0)
    (hy_b : sumFin (fun i => y i * b i) < 0) : False := by
  have h1 : sumFin (fun i => y i * dotFin (A i) x) ≤ sumFin (fun i => y i * b i) :=
    sumFin_le_sumFin (fun i => Rat.mul_le_mul_of_nonneg_left (hx i) (hy_nn i))
  have h2 : sumFin (fun i => y i * dotFin (A i) x) = 0 := by
    have hmul : (fun i => y i * dotFin (A i) x) =
        fun i => sumFin (fun j => (y i * A i j) * x j) := by
      funext i
      unfold dotFin
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro j; grind
    rw [hmul, sumFin_comm]
    have hzero : ∀ j : Fin n, sumFin (fun i => (y i * A i j) * x j) = 0 := by
      intro j
      rw [sumFin_mul_right, hy_A j, Rat.zero_mul]
    rw [sumFin_congr hzero, sumFin_zero]
  rw [h2] at h1
  exact (Rat.not_le.mpr hy_b) h1

/-! ## 4. 二者択一の定理から導出する強双対性と証明付き線形計画ソルバー -/

/-- `Fin (a + b) → Rat` の前半 `Fin a` を取り出す -/
def takeLeft {a b : Nat} (f : Fin (a + b) → Rat) (i : Fin a) : Rat :=
  f ⟨i.val, by omega⟩

/-- `Fin (a + b) → Rat` の後半 `Fin b` を取り出す -/
def takeRight {a b : Nat} (f : Fin (a + b) → Rat) (j : Fin b) : Rat :=
  f ⟨a + j.val, by omega⟩

theorem appendFin_take {a b : Nat} (f : Fin (a + b) → Rat) :
    appendFin (takeLeft f) (takeRight f) = f := by
  funext i
  unfold appendFin takeLeft takeRight
  by_cases h : i.val < a
  · simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte]
    congr 1; apply Fin.ext; simp; omega

theorem sumFin_split {a b : Nat} (f : Fin (a + b) → Rat) :
    sumFin f = sumFin (takeLeft f) + sumFin (takeRight f) := by
  conv => lhs; rw [← appendFin_take f]
  exact sumFin_append (takeLeft f) (takeRight f)

/-- 単位負ベクトル `-e_k` との内積は `-x k` -/
theorem dotFin_negUnit {n : Nat} (k : Fin n) (x : Fin n → Rat) :
    dotFin (fun j => if j = k then (-1 : Rat) else 0) x = -x k := by
  unfold dotFin
  have heq : (fun j => (if j = k then (-1 : Rat) else 0) * x j) =
      fun j => -((if j = k then (1 : Rat) else 0) * x j) := by
    funext j; by_cases h : j = k <;> simp only [h, ↓reduceIte] <;> grind
  rw [heq, sumFin_neg, sumFin_single]

/-- 主問題 `max cᵀx s.t. Ax ≤ b, x ≥ 0` の実行可能性 -/
def IsPrimalFeasible {m n : Nat} (A : Fin m → Fin n → Rat) (b : Fin m → Rat)
    (x : Fin n → Rat) : Prop :=
  (∀ j : Fin n, 0 ≤ x j) ∧ (∀ i : Fin m, dotFin (A i) x ≤ b i)

/-- 双対問題 `min bᵀy s.t. Aᵀy ≥ c, y ≥ 0` の実行可能性 -/
def IsDualFeasible {m n : Nat} (A : Fin m → Fin n → Rat) (c : Fin n → Rat)
    (y : Fin m → Rat) : Prop :=
  (∀ i : Fin m, 0 ≤ y i) ∧ (∀ j : Fin n, c j ≤ sumFin (fun i => y i * A i j))

/-- **弱双対性 (Weak Duality)**: 任意の主実行可能解 `x` と双対実行可能解 `y` に対して `cᵀx ≤ bᵀy` -/
theorem weak_duality {m n : Nat} {A : Fin m → Fin n → Rat} {b : Fin m → Rat} {c : Fin n → Rat}
    {x : Fin n → Rat} {y : Fin m → Rat}
    (hx : IsPrimalFeasible A b x) (hy : IsDualFeasible A c y) :
    dotFin c x ≤ dotFin b y := by
  have h1 : dotFin c x ≤ sumFin (fun j => sumFin (fun i => y i * A i j) * x j) :=
    sumFin_le_sumFin (fun j => Rat.mul_le_mul_of_nonneg_right (hy.2 j) (hx.1 j))
  have h2 : sumFin (fun j => sumFin (fun i => y i * A i j) * x j) =
      sumFin (fun i => y i * dotFin (A i) x) := by
    have hL : (fun j => sumFin (fun i => y i * A i j) * x j) =
        fun j => sumFin (fun i => y i * (A i j * x j)) := by
      funext j; rw [← sumFin_mul_right]; apply sumFin_congr; intro i; grind
    have hR : (fun i => y i * dotFin (A i) x) =
        fun i => sumFin (fun j => y i * (A i j * x j)) := by
      funext i; unfold dotFin; rw [← sumFin_mul_left]
    rw [hL, hR, sumFin_comm]
  have h3 : sumFin (fun i => y i * dotFin (A i) x) ≤ dotFin b y := by
    rw [dotFin_comm]
    exact sumFin_le_sumFin (fun i => Rat.mul_le_mul_of_nonneg_left (hx.2 i) (hy.1 i))
  exact Rat.le_trans h1 (by rw [h2]; exact h3)

/-! ### 主問題・双対問題・主双対連立系の構築 -/

/-- 主問題の不等式系: `Ax ≤ b` と `-x ≤ 0`（計 `m + n` 本） -/
def primalA {m n : Nat} (A : Fin m → Fin n → Rat) : Fin (m + n) → Fin n → Rat :=
  fun r j =>
    if h : r.val < m then A ⟨r.val, h⟩ j
    else if j.val = r.val - m then -1 else 0

def primalB {m n : Nat} (b : Fin m → Rat) : Fin (m + n) → Rat :=
  fun r => if h : r.val < m then b ⟨r.val, h⟩ else 0

theorem primalSys_iff {m n : Nat} (A : Fin m → Fin n → Rat) (b : Fin m → Rat) (x : Fin n → Rat) :
    SatisfiesSys (primalA A) (primalB b) x ↔ IsPrimalFeasible A b x := by
  constructor
  · intro hsat
    refine ⟨fun j => ?_, fun i => ?_⟩
    · have h := hsat ⟨m + j.val, by omega⟩
      have hrow : primalA A ⟨m + j.val, by omega⟩ = fun k => if k = j then (-1 : Rat) else 0 := by
        funext k; unfold primalA
        have hnot : ¬ (m + j.val < m) := by omega
        simp only [hnot, ↓reduceDIte]
        have hiff : k.val = m + j.val - m ↔ k = j := by
          constructor
          · intro hv; apply Fin.ext; omega
          · intro hk; rw [hk]; omega
        by_cases hk : k = j
        · subst hk
          have heq' : k.val = m + k.val - m := by omega
          simp only [↓reduceIte, ← heq']
        · have hne : ¬ (k.val = m + j.val - m) := fun hv => hk (hiff.mp hv)
          simp only [hk, hne, ↓reduceIte]
      have hrhs : primalB (n := n) b ⟨m + j.val, by omega⟩ = 0 := by
        unfold primalB
        have hnot : ¬ (m + j.val < m) := by omega
        dsimp only; simp only [hnot, ↓reduceDIte]
      rw [hrow, hrhs, dotFin_negUnit] at h
      have := rat_neg_nonneg h
      rw [Rat.neg_neg] at this
      exact this
    · have h := hsat ⟨i.val, by omega⟩
      have hrow : primalA A ⟨i.val, by omega⟩ = A i := by
        funext k; unfold primalA; simp [i.isLt]
      have hrhs : primalB (n := n) b ⟨i.val, by omega⟩ = b i := by
        unfold primalB; simp [i.isLt]
      rw [hrow, hrhs] at h; exact h
  · intro ⟨hnn, hAx⟩ r
    unfold primalA primalB
    by_cases hr : r.val < m
    · simp only [hr, ↓reduceDIte]; exact hAx ⟨r.val, hr⟩
    · simp only [hr, ↓reduceDIte]
      let j : Fin n := ⟨r.val - m, by omega⟩
      have hrow : (fun k : Fin n => if k.val = r.val - m then (-1 : Rat) else 0) =
          fun k : Fin n => if k = j then (-1 : Rat) else 0 := by
        funext k
        by_cases hk : k = j
        · subst hk; simp [j]
        · have hne : k.val ≠ r.val - m := fun hv => hk (Fin.ext hv)
          simp [hk, hne]
      rw [hrow, dotFin_negUnit]
      have := rat_neg_le_neg (hnn j)
      have hz : -(0 : Rat) = 0 := by decide
      rw [hz] at this; exact this

/-- 双対問題の不等式系: `-Aᵀy ≤ -c` と `-y ≤ 0`（計 `n + m` 本） -/
def dualA {m n : Nat} (A : Fin m → Fin n → Rat) : Fin (n + m) → Fin m → Rat :=
  fun r i =>
    if h : r.val < n then -(A i ⟨r.val, h⟩)
    else if i.val = r.val - n then -1 else 0

def dualB {m n : Nat} (c : Fin n → Rat) : Fin (n + m) → Rat :=
  fun r => if h : r.val < n then -(c ⟨r.val, h⟩) else 0

theorem dualSys_iff {m n : Nat} (A : Fin m → Fin n → Rat) (c : Fin n → Rat) (y : Fin m → Rat) :
    SatisfiesSys (dualA A) (dualB c) y ↔ IsDualFeasible A c y := by
  constructor
  · intro hsat
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have h := hsat ⟨n + i.val, by omega⟩
      have hrow : dualA A ⟨n + i.val, by omega⟩ = fun k => if k = i then (-1 : Rat) else 0 := by
        funext k; unfold dualA
        have hnot : ¬ (n + i.val < n) := by omega
        simp only [hnot, ↓reduceDIte]
        have hiff : k.val = n + i.val - n ↔ k = i := by
          constructor
          · intro hv; apply Fin.ext; omega
          · intro hk; rw [hk]; omega
        by_cases hk : k = i
        · subst hk
          have heq' : k.val = n + k.val - n := by omega
          simp only [↓reduceIte, ← heq']
        · have hne : ¬ (k.val = n + i.val - n) := fun hv => hk (hiff.mp hv)
          simp only [hk, hne, ↓reduceIte]
      have hrhs : dualB (m := m) c ⟨n + i.val, by omega⟩ = 0 := by
        unfold dualB
        have hnot : ¬ (n + i.val < n) := by omega
        dsimp only; simp only [hnot, ↓reduceDIte]
      rw [hrow, hrhs, dotFin_negUnit] at h
      have := rat_neg_nonneg h; rw [Rat.neg_neg] at this; exact this
    · have h := hsat ⟨j.val, by omega⟩
      have hrow : dualA A ⟨j.val, by omega⟩ = fun i => -(A i j) := by
        funext i; unfold dualA; simp [j.isLt]
      have hrhs : dualB (m := m) c ⟨j.val, by omega⟩ = -(c j) := by
        unfold dualB; simp [j.isLt]
      rw [hrow, hrhs] at h
      unfold dotFin at h
      have hneg : sumFin (fun i => -(A i j) * y i) = -sumFin (fun i => y i * A i j) := by
        rw [← sumFin_neg]; apply sumFin_congr; intro i; grind
      rw [hneg] at h
      have := rat_neg_le_neg h; rw [Rat.neg_neg, Rat.neg_neg] at this; exact this
  · intro ⟨hnn, hATy⟩ r
    unfold dualA dualB
    by_cases hr : r.val < n
    · simp only [hr, ↓reduceDIte]
      unfold dotFin
      have hneg : sumFin (fun i => -(A i ⟨r.val, hr⟩) * y i) =
          -sumFin (fun i => y i * A i ⟨r.val, hr⟩) := by
        rw [← sumFin_neg]; apply sumFin_congr; intro i; grind
      rw [hneg]
      exact rat_neg_le_neg (hATy ⟨r.val, hr⟩)
    · simp only [hr, ↓reduceDIte]
      let i : Fin m := ⟨r.val - n, by omega⟩
      have hrow : (fun k : Fin m => if k.val = r.val - n then (-1 : Rat) else 0) =
          fun k : Fin m => if k = i then (-1 : Rat) else 0 := by
        funext k
        by_cases hk : k = i
        · subst hk; simp [i]
        · have hne : k.val ≠ r.val - n := fun hv => hk (Fin.ext hv)
          simp [hk, hne]
      rw [hrow, dotFin_negUnit]
      have := rat_neg_le_neg (hnn i)
      have hz : -(0 : Rat) = 0 := by decide
      rw [hz] at this; exact this

/--
主・双対連立最適性システム `optSys`:
変数 `z = (x, y) : Fin (n + m) → Rat` に対し、
- `m + n` 本: 主実行可能性 (`Ax ≤ b, -x ≤ 0`)
- `n + m` 本: 双対実行可能性 (`-Aᵀy ≤ -c, -y ≤ 0`)
- `1` 本: 逆弱双対不等式 (`bᵀy - cᵀx ≤ 0`, すなわち `cᵀx ≥ bᵀy`)
-/
def optA {m n : Nat} (A : Fin m → Fin n → Rat) (b : Fin m → Rat) (c : Fin n → Rat) :
    Fin (((m + n) + (n + m)) + 1) → Fin (n + m) → Rat :=
  fun r =>
    if h1 : r.val < m + n then
      appendFin (primalA A ⟨r.val, h1⟩) (fun _ => 0)
    else if h2 : r.val < (m + n) + (n + m) then
      appendFin (fun _ => 0) (dualA A ⟨r.val - (m + n), by omega⟩)
    else
      appendFin (fun j => -(c j)) b

def optB {m n : Nat} (b : Fin m → Rat) (c : Fin n → Rat) :
    Fin (((m + n) + (n + m)) + 1) → Rat :=
  fun r =>
    if h1 : r.val < m + n then
      primalB (n := n) b ⟨r.val, h1⟩
    else if h2 : r.val < (m + n) + (n + m) then
      dualB (m := m) c ⟨r.val - (m + n), by omega⟩
    else
      0

/-- `optSys` の解 `z = (x, y)` は、自動的に主最適解・双対最適解かつ強双対性 `cᵀx = bᵀy` を満たす -/
theorem optSys_feasible_implies_optimal {m n : Nat}
    {A : Fin m → Fin n → Rat} {b : Fin m → Rat} {c : Fin n → Rat}
    {z : Fin (n + m) → Rat} (hz : SatisfiesSys (optA A b c) (optB b c) z) :
    let x := takeLeft z
    let y := takeRight z
    IsPrimalFeasible A b x ∧
    (∀ x', IsPrimalFeasible A b x' → dotFin c x' ≤ dotFin c x) ∧
    IsDualFeasible A c y ∧
    dotFin c x = dotFin b y := by
  let x := takeLeft z
  let y := takeRight z
  have hz_eq : z = appendFin x y := (appendFin_take z).symm
  have hprimal : IsPrimalFeasible A b x := by
    rw [← primalSys_iff]
    intro r
    have h := hz ⟨r.val, by omega⟩
    have hrow : optA A b c ⟨r.val, by omega⟩ = appendFin (primalA A r) (fun _ => 0) := by
      unfold optA; simp [r.isLt]
    have hrhs : optB b c ⟨r.val, by omega⟩ = primalB (n := n) b r := by
      unfold optB; simp [r.isLt]
    rw [hrow, hrhs, hz_eq, dotFin_append] at h
    have hz0 : dotFin (fun _ : Fin m => (0 : Rat)) y = 0 := by
      unfold dotFin; rw [sumFin_congr (fun _ => Rat.zero_mul _), sumFin_zero]
    rw [hz0, Rat.add_zero] at h
    exact h
  have hdual : IsDualFeasible A c y := by
    rw [← dualSys_iff]
    intro r
    have h := hz ⟨(m + n) + r.val, by omega⟩
    have hnot1 : ¬ ((m + n) + r.val < m + n) := by omega
    have hlt2 : (m + n) + r.val < (m + n) + (n + m) := by omega
    have hrow : optA A b c ⟨(m + n) + r.val, by omega⟩ = appendFin (fun _ => 0) (dualA A r) := by
      unfold optA
      simp only [hnot1, hlt2, ↓reduceDIte]
      congr 1; funext k; congr 1; apply Fin.ext; simp
    have hrhs : optB b c ⟨(m + n) + r.val, by omega⟩ = dualB (m := m) c r := by
      unfold optB
      simp only [hnot1, hlt2, ↓reduceDIte]
      congr 1; apply Fin.ext; simp
    rw [hrow, hrhs, hz_eq, dotFin_append] at h
    have hz0 : dotFin (fun _ : Fin n => (0 : Rat)) x = 0 := by
      unfold dotFin; rw [sumFin_congr (fun _ => Rat.zero_mul _), sumFin_zero]
    rw [hz0, Rat.zero_add] at h
    exact h
  have hrev : dotFin b y ≤ dotFin c x := by
    have h := hz (Fin.last ((m + n) + (n + m)))
    have hnot1 : ¬ ((m + n) + (n + m) < m + n) := by omega
    have hnot2 : ¬ ((m + n) + (n + m) < (m + n) + (n + m)) := by omega
    have hrow : optA A b c (Fin.last ((m + n) + (n + m))) = appendFin (fun j => -(c j)) b := by
      unfold optA; simp only [Fin.val_last, hnot1, hnot2, ↓reduceDIte]
    have hrhs : optB b c (Fin.last ((m + n) + (n + m))) = 0 := by
      unfold optB; simp only [Fin.val_last, hnot1, hnot2, ↓reduceDIte]
    rw [hrow, hrhs, hz_eq, dotFin_append] at h
    have hneg : dotFin (fun j => -(c j)) x = -dotFin c x := by
      unfold dotFin; rw [← sumFin_neg]; apply sumFin_congr; intro j; grind
    rw [hneg] at h
    have hsub : 0 ≤ dotFin c x - dotFin b y := by
      have heq : dotFin c x - dotFin b y = -(-dotFin c x + dotFin b y) := by grind
      rw [heq]; exact rat_neg_nonneg h
    exact rat_sub_nonneg.mp hsub
  have hstrong : dotFin c x = dotFin b y :=
    rat_le_antisymm (weak_duality hprimal hdual) hrev
  refine ⟨hprimal, ?_, hdual, hstrong⟩
  intro x' hx'
  rw [hstrong]
  exact weak_duality hx' hdual

/--
**強双対性の核心補題**:
主実行可能解 `x0` と双対実行可能解 `y0` が両方存在するならば、`optSys` が実行不能になることはない。
（`optSys` の Farkas 証明書 `w = (u, p, v, q, λ)` から直接矛盾を導く）
-/
theorem optSys_not_infeasible_of_primal_dual {m n : Nat}
    {A : Fin m → Fin n → Rat} {b : Fin m → Rat} {c : Fin n → Rat}
    {x0 : Fin n → Rat} (hx0 : IsPrimalFeasible A b x0)
    {y0 : Fin m → Rat} (hy0 : IsDualFeasible A c y0)
    {w : Fin (((m + n) + (n + m)) + 1) → Rat}
    (hw_nn : ∀ r, 0 ≤ w r)
    (hw_A : ∀ col : Fin (n + m), sumFin (fun r => w r * optA A b c r col) = 0)
    (hw_b : sumFin (fun r => w r * optB b c r) < 0) : False := by
  let wMain : Fin ((m + n) + (n + m)) → Rat := fun r => w r.castSucc
  let wP : Fin (m + n) → Rat := takeLeft wMain
  let wD : Fin (n + m) → Rat := takeRight wMain
  let u : Fin m → Rat := takeLeft wP
  let p : Fin n → Rat := takeRight wP
  let v : Fin n → Rat := takeLeft wD
  let q : Fin m → Rat := takeRight wD
  let lam : Rat := w (Fin.last ((m + n) + (n + m)))
  have hu_nn : ∀ i, 0 ≤ u i := fun i => hw_nn _
  have hp_nn : ∀ j, 0 ≤ p j := fun j => hw_nn _
  have hv_nn : ∀ j, 0 ≤ v j := fun j => hw_nn _
  have hq_nn : ∀ i, 0 ≤ q i := fun i => hw_nn _
  have hlam_nn : 0 ≤ lam := hw_nn _
  -- 1. x 列の係数和 = 0 から `Aᵀ u = λ c + p`（よって `λ c ≤ Aᵀ u`）を導く
  have hATu : ∀ j : Fin n, lam * c j ≤ sumFin (fun i => u i * A i j) := by
    intro j
    have hcol := hw_A ⟨j.val, by omega⟩
    simp only [sumFin] at hcol
    rw [sumFin_split (fun r : Fin ((m + n) + (n + m)) =>
        w r.castSucc * optA A b c r.castSucc ⟨j.val, by omega⟩)] at hcol
    -- 後半 (dual ブロック) の x 列はすべて 0
    have hD_zero : sumFin (takeRight (fun r : Fin ((m + n) + (n + m)) =>
        w r.castSucc * optA A b c r.castSucc ⟨j.val, by omega⟩)) = 0 := by
      have hz : ∀ r : Fin (n + m),
          takeRight (fun r : Fin ((m + n) + (n + m)) =>
            w r.castSucc * optA A b c r.castSucc ⟨j.val, by omega⟩) r = 0 := by
        intro r
        unfold takeRight optA
        have hnot1 : ¬ ((m + n) + r.val < m + n) := by omega
        have hlt2 : (m + n) + r.val < (m + n) + (n + m) := by omega
        simp only [Fin.val_castSucc, hnot1, hlt2, ↓reduceDIte]
        unfold appendFin; simp [j.isLt]
      rw [sumFin_congr hz, sumFin_zero]
    rw [hD_zero, Rat.add_zero] at hcol
    -- 前半 (primal ブロック) を u と p に分割
    rw [sumFin_split] at hcol
    have hU_eq : sumFin (takeLeft (takeLeft (fun r : Fin ((m + n) + (n + m)) =>
        w r.castSucc * optA A b c r.castSucc ⟨j.val, by omega⟩))) =
        sumFin (fun i => u i * A i j) := by
      apply sumFin_congr; intro i
      unfold takeLeft optA appendFin primalA
      have h1 : i.val < m + n := by omega
      simp only [Fin.val_castSucc, h1, ↓reduceDIte, j.isLt, i.isLt]
      rfl
    have hP_eq : sumFin (takeRight (takeLeft (fun r : Fin ((m + n) + (n + m)) =>
        w r.castSucc * optA A b c r.castSucc ⟨j.val, by omega⟩))) = -p j := by
      have heq : takeRight (takeLeft (fun r : Fin ((m + n) + (n + m)) =>
          w r.castSucc * optA A b c r.castSucc ⟨j.val, by omega⟩)) =
          fun k => (if k = j then (-1 : Rat) else 0) * p k := by
        funext k
        unfold takeRight takeLeft optA appendFin primalA
        have h1 : m + k.val < m + n := by omega
        have hnotm : ¬ (m + k.val < m) := by omega
        simp only [Fin.val_castSucc, h1, hnotm, ↓reduceDIte, j.isLt]
        have hiff : j.val = m + k.val - m ↔ k = j := by
          constructor
          · intro hv; apply Fin.ext; omega
          · intro hk; rw [hk]; omega
        by_cases hk : k = j
        · subst hk
          have heq' : k.val = m + k.val - m := by omega
          simp only [↓reduceIte, ← heq']
          dsimp only [p, wP, wMain, takeRight, takeLeft]; grind
        · have hne : ¬ (j.val = m + k.val - m) := fun hv => hk (hiff.mp hv)
          simp only [hk, hne, ↓reduceIte, Rat.mul_zero, Rat.zero_mul]
      rw [heq]
      exact dotFin_negUnit j p
    have hLast_eq : w (Fin.last ((m + n) + (n + m))) *
        optA A b c (Fin.last ((m + n) + (n + m))) ⟨j.val, by omega⟩ = -(lam * c j) := by
      unfold optA appendFin
      have hnot1 : ¬ ((m + n) + (n + m) < m + n) := by omega
      have hnot2 : ¬ ((m + n) + (n + m) < (m + n) + (n + m)) := by omega
      simp only [Fin.val_last, hnot1, hnot2, ↓reduceDIte, j.isLt]
      dsimp only [lam]; grind
    rw [hU_eq, hP_eq, hLast_eq] at hcol
    have hsub : 0 ≤ sumFin (fun i => u i * A i j) - lam * c j := by
      have heq : sumFin (fun i => u i * A i j) - lam * c j = p j := by grind
      rw [heq]; exact hp_nn j
    exact rat_sub_nonneg.mp hsub
  -- 2. y 列の係数和 = 0 から `-A v - q + λ b = 0`（よって `A v ≤ λ b`）を導く
  have hAv : ∀ i : Fin m, dotFin (A i) v ≤ lam * b i := by
    intro i
    have hcol := hw_A ⟨n + i.val, by omega⟩
    simp only [sumFin] at hcol
    rw [sumFin_split (fun r : Fin ((m + n) + (n + m)) =>
        w r.castSucc * optA A b c r.castSucc ⟨n + i.val, by omega⟩)] at hcol
    -- 前半 (primal ブロック) の y 列はすべて 0
    have hP_zero : sumFin (takeLeft (fun r : Fin ((m + n) + (n + m)) =>
        w r.castSucc * optA A b c r.castSucc ⟨n + i.val, by omega⟩)) = 0 := by
      have hz : ∀ r : Fin (m + n),
          takeLeft (fun r : Fin ((m + n) + (n + m)) =>
            w r.castSucc * optA A b c r.castSucc ⟨n + i.val, by omega⟩) r = 0 := by
        intro r
        unfold takeLeft optA appendFin
        have hnotn : ¬ (n + i.val < n) := by omega
        simp only [Fin.val_castSucc, r.isLt, hnotn, ↓reduceDIte, Rat.mul_zero]
      rw [sumFin_congr hz, sumFin_zero]
    rw [hP_zero, Rat.zero_add] at hcol
    -- 後半 (dual ブロック) を v と q に分割
    rw [sumFin_split] at hcol
    have hV_eq : sumFin (takeLeft (takeRight (fun r : Fin ((m + n) + (n + m)) =>
        w r.castSucc * optA A b c r.castSucc ⟨n + i.val, by omega⟩))) =
        -dotFin (A i) v := by
      unfold dotFin
      rw [← sumFin_neg]
      apply sumFin_congr; intro j
      unfold takeLeft takeRight optA appendFin dualA
      have hnot1 : ¬ ((m + n) + j.val < m + n) := by omega
      have hlt2 : (m + n) + j.val < (m + n) + (n + m) := by omega
      have hnotn : ¬ (n + i.val < n) := by omega
      have hsub_n : (m + n) + j.val - (m + n) < n := by omega
      simp only [Fin.val_castSucc, hnot1, hlt2, hnotn, ↓reduceDIte]
      have h1 : (⟨(m + n) + j.val - (m + n), by omega⟩ : Fin (n + m)).val < n := hsub_n
      simp only [h1, ↓reduceDIte]
      have hfi : (⟨n + i.val - n, by omega⟩ : Fin m) = i := Fin.ext (by simp)
      have hfj : (⟨((m + n) + j.val - (m + n)), hsub_n⟩ : Fin n) = j := Fin.ext (by simp)
      rw [hfi, hfj]
      dsimp only [v, wD, wMain, takeLeft, takeRight]
      grind
    have hQ_eq : sumFin (takeRight (takeRight (fun r : Fin ((m + n) + (n + m)) =>
        w r.castSucc * optA A b c r.castSucc ⟨n + i.val, by omega⟩))) = -q i := by
      have heq : takeRight (takeRight (fun r : Fin ((m + n) + (n + m)) =>
          w r.castSucc * optA A b c r.castSucc ⟨n + i.val, by omega⟩)) =
          fun k => (if k = i then (-1 : Rat) else 0) * q k := by
        funext k
        unfold takeRight optA appendFin dualA
        have hnot1 : ¬ ((m + n) + (n + k.val) < m + n) := by omega
        have hlt2 : (m + n) + (n + k.val) < (m + n) + (n + m) := by omega
        have hnotn : ¬ (n + i.val < n) := by omega
        have hnot_sub : ¬ ((m + n) + (n + k.val) - (m + n) < n) := by omega
        simp only [Fin.val_castSucc, hnot1, hlt2, hnotn, hnot_sub, ↓reduceDIte]
        have hiff : n + i.val - n = (m + n) + (n + k.val) - (m + n) - n ↔ k = i := by
          constructor
          · intro hv; apply Fin.ext; omega
          · intro hk; rw [hk]; omega
        by_cases hk : k = i
        · subst hk
          have heq' : n + k.val - n = (m + n) + (n + k.val) - (m + n) - n := by omega
          simp only [↓reduceIte, ← heq']
          dsimp only [q, wD, wMain, takeRight]; grind
        · have hne : ¬ (n + i.val - n = (m + n) + (n + k.val) - (m + n) - n) :=
            fun hv => hk (hiff.mp hv)
          simp only [hk, hne, ↓reduceIte, Rat.mul_zero, Rat.zero_mul]
      rw [heq]
      exact dotFin_negUnit i q
    have hLast_eq : w (Fin.last ((m + n) + (n + m))) *
        optA A b c (Fin.last ((m + n) + (n + m))) ⟨n + i.val, by omega⟩ = lam * b i := by
      unfold optA appendFin
      have hnot1 : ¬ ((m + n) + (n + m) < m + n) := by omega
      have hnot2 : ¬ ((m + n) + (n + m) < (m + n) + (n + m)) := by omega
      have hnotn : ¬ (n + i.val < n) := by omega
      simp only [Fin.val_last, hnot1, hnot2, hnotn, ↓reduceDIte]
      have hfi : (⟨n + i.val - n, by omega⟩ : Fin m) = i := Fin.ext (by simp)
      rw [hfi]
    rw [hV_eq, hQ_eq, hLast_eq] at hcol
    have hsub : 0 ≤ lam * b i - dotFin (A i) v := by
      have heq : lam * b i - dotFin (A i) v = q i := by grind
      rw [heq]; exact hq_nn i
    exact rat_sub_nonneg.mp hsub
  -- 3. 右辺和 < 0 から `bᵀ u < cᵀ v` を導く
  have hbu_lt_cv : dotFin b u < dotFin c v := by
    simp only [sumFin] at hw_b
    have hLast0 : w (Fin.last ((m + n) + (n + m))) *
        optB (m := m) (n := n) b c (Fin.last ((m + n) + (n + m))) = 0 := by
      unfold optB
      have hnot1 : ¬ ((m + n) + (n + m) < m + n) := by omega
      have hnot2 : ¬ ((m + n) + (n + m) < (m + n) + (n + m)) := by omega
      simp only [Fin.val_last, hnot1, hnot2, ↓reduceDIte, Rat.mul_zero]
    rw [hLast0, Rat.add_zero] at hw_b
    rw [sumFin_split (fun r : Fin ((m + n) + (n + m)) =>
        w r.castSucc * optB b c r.castSucc)] at hw_b
    rw [sumFin_split (takeLeft _), sumFin_split (takeRight _)] at hw_b
    have hU : sumFin (takeLeft (takeLeft (fun r : Fin ((m + n) + (n + m)) =>
        w r.castSucc * optB b c r.castSucc))) = dotFin b u := by
      rw [dotFin_comm]; apply sumFin_congr; intro i
      unfold takeLeft optB primalB
      have h1 : i.val < m + n := by omega
      simp only [Fin.val_castSucc, h1, i.isLt, ↓reduceDIte]; rfl
    have hP0 : sumFin (takeRight (takeLeft (fun r : Fin ((m + n) + (n + m)) =>
        w r.castSucc * optB b c r.castSucc))) = 0 := by
      have hz : ∀ j : Fin n, takeRight (takeLeft (fun r : Fin ((m + n) + (n + m)) =>
          w r.castSucc * optB b c r.castSucc)) j = 0 := by
        intro j; unfold takeRight takeLeft optB primalB
        have h1 : m + j.val < m + n := by omega
        have hnotm : ¬ (m + j.val < m) := by omega
        simp only [Fin.val_castSucc, h1, hnotm, ↓reduceDIte, Rat.mul_zero]
      rw [sumFin_congr hz, sumFin_zero]
    have hV : sumFin (takeLeft (takeRight (fun r : Fin ((m + n) + (n + m)) =>
        w r.castSucc * optB b c r.castSucc))) = -dotFin c v := by
      unfold dotFin; rw [← sumFin_neg]; apply sumFin_congr; intro j
      unfold takeLeft takeRight optB dualB
      have hnot1 : ¬ ((m + n) + j.val < m + n) := by omega
      have hlt2 : (m + n) + j.val < (m + n) + (n + m) := by omega
      have hsub_n : (m + n) + j.val - (m + n) < n := by omega
      simp only [Fin.val_castSucc, hnot1, hlt2, ↓reduceDIte]
      have h1 : (⟨(m + n) + j.val - (m + n), by omega⟩ : Fin (n + m)).val < n := hsub_n
      simp only [h1, ↓reduceDIte]
      have hfj : (⟨(m + n) + j.val - (m + n), hsub_n⟩ : Fin n) = j := Fin.ext (by simp)
      rw [hfj]
      dsimp only [v, wD, wMain, takeLeft, takeRight]; grind
    have hQ0 : sumFin (takeRight (takeRight (fun r : Fin ((m + n) + (n + m)) =>
        w r.castSucc * optB b c r.castSucc))) = 0 := by
      have hz : ∀ i : Fin m, takeRight (takeRight (fun r : Fin ((m + n) + (n + m)) =>
          w r.castSucc * optB b c r.castSucc)) i = 0 := by
        intro i; unfold takeRight optB dualB
        have hnot1 : ¬ ((m + n) + (n + i.val) < m + n) := by omega
        have hlt2 : (m + n) + (n + i.val) < (m + n) + (n + m) := by omega
        have hnot_sub : ¬ ((m + n) + (n + i.val) - (m + n) < n) := by omega
        simp only [Fin.val_castSucc, hnot1, hlt2, hnot_sub, ↓reduceDIte, Rat.mul_zero]
      rw [sumFin_congr hz, sumFin_zero]
    rw [hU, hP0, hV, hQ0, Rat.add_zero, Rat.add_zero] at hw_b
    have hpos : 0 < dotFin c v - dotFin b u := by
      have heq : dotFin c v - dotFin b u = -(dotFin b u + -dotFin c v) := by grind
      rw [heq]; exact rat_neg_pos hw_b
    have := rat_add_lt_add_left (c := dotFin b u) hpos
    have h1 : dotFin b u + 0 = dotFin b u := Rat.add_zero _
    have h2 : dotFin b u + (dotFin c v - dotFin b u) = dotFin c v := by grind
    rw [h1, h2] at this
    exact this
  -- 4. λ > 0 か λ = 0 で場合分けして矛盾を導く
  by_cases hlam_pos : 0 < lam
  · -- λ > 0: (v / λ, u / λ) が主・双対実行可能だが弱双対性に反する
    have hlam_ne : lam ≠ 0 := rat_ne_of_gt hlam_pos
    let xTilde : Fin n → Rat := fun j => v j / lam
    let yTilde : Fin m → Rat := fun i => u i / lam
    have hxT : IsPrimalFeasible A b xTilde := by
      refine ⟨fun j => rat_div_nonneg (hv_nn j) hlam_pos, fun i => ?_⟩
      have hdot : dotFin (A i) xTilde = dotFin (A i) v / lam := by
        unfold dotFin xTilde
        have hm : (fun j => A i j * (v j / lam)) = fun j => lam⁻¹ * (A i j * v j) := by
          funext j; rw [Rat.div_def]; grind
        rw [hm, sumFin_mul_left, Rat.div_def, Rat.mul_comm]
      rw [hdot]
      have hmul := Rat.mul_le_mul_of_nonneg_right (hAv i) (Rat.le_of_lt (Rat.inv_pos.mpr hlam_pos))
      rw [Rat.div_def]
      have hR : (lam * b i) * lam⁻¹ = b i := by
        rw [Rat.mul_comm lam (b i), Rat.mul_assoc, Rat.mul_inv_cancel lam hlam_ne, Rat.mul_one]
      rw [hR] at hmul; exact hmul
    have hyT : IsDualFeasible A c yTilde := by
      refine ⟨fun i => rat_div_nonneg (hu_nn i) hlam_pos, fun j => ?_⟩
      have hsum : sumFin (fun i => yTilde i * A i j) = sumFin (fun i => u i * A i j) / lam := by
        have hm : (fun i => (u i / lam) * A i j) = fun i => lam⁻¹ * (u i * A i j) := by
          funext i; rw [Rat.div_def]; grind
        dsimp only [yTilde]; rw [hm, sumFin_mul_left, Rat.div_def, Rat.mul_comm]
      rw [hsum]
      have hmul := Rat.mul_le_mul_of_nonneg_right (hATu j) (Rat.le_of_lt (Rat.inv_pos.mpr hlam_pos))
      rw [Rat.div_def]
      have hL : (lam * c j) * lam⁻¹ = c j := by
        rw [Rat.mul_comm lam (c j), Rat.mul_assoc, Rat.mul_inv_cancel lam hlam_ne, Rat.mul_one]
      rw [hL] at hmul; exact hmul
    have hwd := weak_duality hxT hyT
    have hcxT : dotFin c xTilde = dotFin c v / lam := by
      unfold dotFin xTilde
      have hm : (fun j => c j * (v j / lam)) = fun j => lam⁻¹ * (c j * v j) := by
        funext j; rw [Rat.div_def]; grind
      rw [hm, sumFin_mul_left, Rat.div_def, Rat.mul_comm]
    have hbyT : dotFin b yTilde = dotFin b u / lam := by
      unfold dotFin yTilde
      have hm : (fun i => b i * (u i / lam)) = fun i => lam⁻¹ * (b i * u i) := by
        funext i; rw [Rat.div_def]; grind
      rw [hm, sumFin_mul_left, Rat.div_def, Rat.mul_comm]
    rw [hcxT, hbyT] at hwd
    have hmul := Rat.mul_le_mul_of_nonneg_right hwd (Rat.le_of_lt hlam_pos)
    rw [rat_div_mul_cancel hlam_ne, rat_div_mul_cancel hlam_ne] at hmul
    exact (Rat.not_le.mpr hbu_lt_cv) hmul
  · -- λ = 0: x0 と y0 を使って 0 ≤ bᵀ u < cᵀ v ≤ 0 の矛盾を導く
    have hlam0 : lam = 0 := rat_le_antisymm (rat_le_of_not_lt hlam_pos) hlam_nn
    have hbu_nonneg : 0 ≤ dotFin b u := by
      have h1 : sumFin (fun i => u i * dotFin (A i) x0) ≤ dotFin b u := by
        rw [dotFin_comm]
        exact sumFin_le_sumFin (fun i => Rat.mul_le_mul_of_nonneg_left (hx0.2 i) (hu_nn i))
      have h2 : sumFin (fun i => u i * dotFin (A i) x0) =
          sumFin (fun j => sumFin (fun i => u i * A i j) * x0 j) := by
        have hL : (fun i => u i * dotFin (A i) x0) = fun i => sumFin (fun j => u i * (A i j * x0 j)) := by
          funext i; unfold dotFin; rw [← sumFin_mul_left]
        have hR : (fun j => sumFin (fun i => u i * A i j) * x0 j) =
            fun j => sumFin (fun i => u i * (A i j * x0 j)) := by
          funext j; rw [← sumFin_mul_right]; apply sumFin_congr; intro i; grind
        rw [hL, hR, sumFin_comm]
      have h3 : 0 ≤ sumFin (fun j => sumFin (fun i => u i * A i j) * x0 j) := by
        apply sumFin_nonneg; intro j
        have hATu0 : 0 ≤ sumFin (fun i => u i * A i j) := by
          have := hATu j; rw [hlam0, Rat.zero_mul] at this; exact this
        exact Rat.mul_nonneg hATu0 (hx0.1 j)
      exact Rat.le_trans h3 (by rw [← h2]; exact h1)
    have hcv_nonpos : dotFin c v ≤ 0 := by
      have h1 : dotFin c v ≤ sumFin (fun j => sumFin (fun i => y0 i * A i j) * v j) :=
        sumFin_le_sumFin (fun j => Rat.mul_le_mul_of_nonneg_right (hy0.2 j) (hv_nn j))
      have h2 : sumFin (fun j => sumFin (fun i => y0 i * A i j) * v j) =
          sumFin (fun i => y0 i * dotFin (A i) v) := by
        have hL : (fun j => sumFin (fun i => y0 i * A i j) * v j) =
            fun j => sumFin (fun i => y0 i * (A i j * v j)) := by
          funext j; rw [← sumFin_mul_right]; apply sumFin_congr; intro i; grind
        have hR : (fun i => y0 i * dotFin (A i) v) =
            fun i => sumFin (fun j => y0 i * (A i j * v j)) := by
          funext i; unfold dotFin; rw [← sumFin_mul_left]
        rw [hL, hR, sumFin_comm]
      have h3 : sumFin (fun i => y0 i * dotFin (A i) v) ≤ 0 := by
        rw [← sumFin_zero (n := m)]
        apply sumFin_le_sumFin; intro i
        have hAv0 : dotFin (A i) v ≤ 0 := by
          have := hAv i; rw [hlam0, Rat.zero_mul] at this; exact this
        have := Rat.mul_le_mul_of_nonneg_left hAv0 (hy0.1 i)
        rw [Rat.mul_zero] at this; exact this
      exact Rat.le_trans h1 (by rw [h2]; exact h3)
    have h0lt0 : (0 : Rat) < 0 := rat_lt_of_le_of_lt hbu_nonneg (rat_lt_of_lt_of_le hbu_lt_cv hcv_nonpos)
    exact rat_lt_irrefl h0lt0

/--
**Farkas の補題の構成的証明から直接得られる証明付き線形計画ソルバーの返り値型** (`Type` 宇宙)。
すべてのケースにデータと完全な数学的証明を同梱する。
-/
inductive LPSolution {m n : Nat} (A : Fin m → Fin n → Rat) (b : Fin m → Rat) (c : Fin n → Rat) : Type where
  | optimal (x : Fin n → Rat) (y : Fin m → Rat)
      (hfeas : IsPrimalFeasible A b x)
      (hopt : ∀ x', IsPrimalFeasible A b x' → dotFin c x' ≤ dotFin c x)
      (hdual : IsDualFeasible A c y)
      (hstrong : dotFin c x = dotFin b y)
  | infeasible (y : Fin m → Rat)
      (hno : ∀ x, ¬ IsPrimalFeasible A b x)
  | unbounded (x0 : Fin n → Rat) (d : Fin n → Rat)
      (hfeas0 : IsPrimalFeasible A b x0)
      (hunb : ∀ M : Rat, ∃ x, IsPrimalFeasible A b x ∧ M < dotFin c x)

/--
**二者択一の定理（Farkas の補題）の構成的証明のみから構築した線形計画ソルバー**。
`max cᵀx  s.t.  Ax ≤ b, x ≥ 0` を有限ステップで必ず解き、
最適解（＋双対最適解＆強双対性証明）／実行不能証明／非有界（＋半直線）のいずれかを返す。
-/
def solveLPByFarkas {m n : Nat} (A : Fin m → Fin n → Rat) (b : Fin m → Rat) (c : Fin n → Rat) :
    LPSolution A b c :=
  match farkasConstructive (optA A b c) (optB b c) with
  | .feasible z hz =>
    let res := optSys_feasible_implies_optimal hz
    .optimal (takeLeft z) (takeRight z) res.1 res.2.1 res.2.2.1 res.2.2.2
  | .infeasible w hw_nn hw_A hw_b =>
    match farkasConstructive (primalA A) (primalB b) with
    | .infeasible yp hyp_nn hyp_A hyp_b =>
      .infeasible (takeLeft yp) (fun x hx =>
        farkas_exclusive ((primalSys_iff A b x).mpr hx) hyp_nn hyp_A hyp_b)
    | .feasible x0 hx0_sys =>
      have hx0 : IsPrimalFeasible A b x0 := (primalSys_iff A b x0).mp hx0_sys
      match farkasConstructive (dualA A) (dualB c) with
      | .feasible y0 hy0_sys =>
        have hy0 : IsDualFeasible A c y0 := (dualSys_iff A c y0).mp hy0_sys
        False.elim (optSys_not_infeasible_of_primal_dual hx0 hy0 hw_nn hw_A hw_b)
      | .infeasible yd hyd_nn hyd_A hyd_b =>
        let d : Fin n → Rat := takeLeft yd
        let s : Fin m → Rat := takeRight yd
        have hd_nn : ∀ j, 0 ≤ d j := fun j => hyd_nn _
        have hs_nn : ∀ i, 0 ≤ s i := fun i => hyd_nn _
        have hAd_nonpos : ∀ i : Fin m, dotFin (A i) d ≤ 0 := by
          intro i
          have hcol := hyd_A i
          rw [sumFin_split (fun r : Fin (n + m) => yd r * dualA A r i)] at hcol
          have hL : sumFin (takeLeft (fun r : Fin (n + m) => yd r * dualA A r i)) = -dotFin (A i) d := by
            unfold dotFin; rw [← sumFin_neg]; apply sumFin_congr; intro j
            unfold takeLeft dualA; simp only [j.isLt, ↓reduceDIte]; dsimp only [d, takeLeft]; grind
          have hR : sumFin (takeRight (fun r : Fin (n + m) => yd r * dualA A r i)) = -s i := by
            have heq : takeRight (fun r : Fin (n + m) => yd r * dualA A r i) =
                fun k => (if k = i then (-1 : Rat) else 0) * s k := by
              funext k; unfold takeRight dualA
              have hnotn : ¬ (n + k.val < n) := by omega
              simp only [hnotn, ↓reduceDIte]
              have hiff : i.val = n + k.val - n ↔ k = i := by
                constructor
                · intro hv; apply Fin.ext; omega
                · intro hk; rw [hk]; omega
              by_cases hk : k = i
              · subst hk
                have heq' : k.val = n + k.val - n := by omega
                simp only [↓reduceIte, ← heq']
                dsimp only [s, takeRight]; grind
              · have hne : ¬ (i.val = n + k.val - n) := fun hv => hk (hiff.mp hv)
                simp only [hk, hne, ↓reduceIte, Rat.mul_zero, Rat.zero_mul]
            rw [heq]; exact dotFin_negUnit i s
          rw [hL, hR] at hcol
          have hsub : dotFin (A i) d = -s i := by grind
          rw [hsub]
          have := rat_neg_le_neg (hs_nn i)
          have hz : -(0 : Rat) = 0 := by decide
          rw [hz] at this; exact this
        have hcd_pos : 0 < dotFin c d := by
          rw [sumFin_split (fun r : Fin (n + m) => yd r * dualB (m := m) c r)] at hyd_b
          have hL : sumFin (takeLeft (fun r : Fin (n + m) => yd r * dualB (m := m) c r)) =
              -dotFin c d := by
            unfold dotFin; rw [← sumFin_neg]; apply sumFin_congr; intro j
            unfold takeLeft dualB; simp only [j.isLt, ↓reduceDIte]; dsimp only [d, takeLeft]; grind
          have hR : sumFin (takeRight (fun r : Fin (n + m) => yd r * dualB (m := m) c r)) = 0 := by
            have hz : ∀ i : Fin m, takeRight (fun r : Fin (n + m) => yd r * dualB (m := m) c r) i = 0 := by
              intro i; unfold takeRight dualB
              have hnotn : ¬ (n + i.val < n) := by omega
              simp only [hnotn, ↓reduceDIte, Rat.mul_zero]
            rw [sumFin_congr hz, sumFin_zero]
          rw [hL, hR, Rat.add_zero] at hyd_b
          have := rat_neg_pos hyd_b; rw [Rat.neg_neg] at this; exact this
        .unbounded x0 d hx0 (fun M => by
          let z0 := dotFin c x0
          let cd := dotFin c d
          let t : Rat := (if M < z0 then 0 else (M - z0) / cd) + 1
          have ht_nn : 0 ≤ t := by
            have hbase : 0 ≤ (if M < z0 then (0 : Rat) else (M - z0) / cd) := by
              by_cases hMz : M < z0
              · simp only [hMz, ↓reduceIte]; exact Rat.le_refl
              · simp only [hMz, ↓reduceIte]
                exact rat_div_nonneg (rat_sub_nonneg.mpr (rat_le_of_not_lt hMz)) hcd_pos
            exact rat_add_nonneg hbase (by decide)
          refine ⟨fun j => x0 j + t * d j, ?_, ?_⟩
          · refine ⟨fun j => rat_add_nonneg (hx0.1 j) (Rat.mul_nonneg ht_nn (hd_nn j)), fun i => ?_⟩
            rw [dotFin_add_right, dotFin_scale_right]
            have hprod : t * dotFin (A i) d ≤ 0 := by
              have := Rat.mul_le_mul_of_nonneg_left (hAd_nonpos i) ht_nn
              rw [Rat.mul_zero] at this; exact this
            have := rat_add_le_add (hx0.2 i) hprod
            rw [Rat.add_zero] at this; exact this
          · rw [dotFin_add_right, dotFin_scale_right]
            change M < z0 + t * cd
            by_cases hMz : M < z0
            · have ht1 : t = 1 := by simp only [t, hMz, ↓reduceIte, Rat.zero_add]
              rw [ht1, Rat.one_mul]
              have h1 := rat_add_lt_add_left (c := z0) hcd_pos
              rw [Rat.add_zero] at h1
              exact rat_lt_trans hMz h1
            · have ht2 : t = (M - z0) / cd + 1 := by simp only [t, hMz, ↓reduceIte]
              rw [ht2, Rat.add_mul, Rat.one_mul, rat_div_mul_cancel (rat_ne_of_gt hcd_pos)]
              have hsimp : z0 + ((M - z0) + cd) = M + cd := by grind
              rw [hsimp]
              have h1 := rat_add_lt_add_left (c := M) hcd_pos
              rw [Rat.add_zero] at h1; exact h1)

/-! ## 5. 構成的証明から得られたソルバーの実行デモ (`#eval` & `#guard`) -/

section Examples

private def vecToList {n : Nat} (v : Fin n → Rat) : List Rat :=
  (List.finRange n).map v

private def formatVec {n : Nat} (v : Fin n → Rat) : String :=
  "[" ++ String.intercalate ", " ((vecToList v).map formatRat) ++ "]"

def formatLPSolution {m n : Nat} {A : Fin m → Fin n → Rat} {b : Fin m → Rat} {c : Fin n → Rat} :
    LPSolution A b c → String
  | .optimal x y _ _ _ _ =>
    s!"Optimal: value = {formatRat (dotFin c x)}, x = {formatVec x}, dual y = {formatVec y}"
  | .infeasible y _ =>
    s!"Infeasible: Farkas certificate y = {formatVec y}"
  | .unbounded x0 d _ _ =>
    s!"Unbounded: base x0 = {formatVec x0}, ray d = {formatVec d}"

/-- 例1 (Simplex.example1 と同じ問題): max 3x₁ + 2x₂  s.t.  x₁ + x₂ ≤ 4, 2x₁ + x₂ ≤ 5, x ≥ 0 -/
def lp1A : Fin 2 → Fin 2 → Rat
  | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 2 | ⟨1, _⟩, ⟨1, _⟩ => 1
def lp1b : Fin 2 → Rat | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 5
def lp1c : Fin 2 → Rat | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2

/-- 例2 (Simplex.example9 と同じ分数解問題): max 3x₁ + 5x₂  s.t.  2x₁ + x₂ ≤ 5, x₁ + 3x₂ ≤ 6, x ≥ 0 -/
def lp2A : Fin 2 → Fin 2 → Rat
  | ⟨0, _⟩, ⟨0, _⟩ => 2 | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 3
def lp2b : Fin 2 → Rat | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 6
def lp2c : Fin 2 → Rat | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 5

/-- 例3 (非有界): max 2x₁ + x₂  s.t.  x₁ - x₂ ≤ 1, x ≥ 0 -/
def lp3A : Fin 1 → Fin 2 → Rat | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => -1
def lp3b : Fin 1 → Rat | ⟨0, _⟩ => 1
def lp3c : Fin 2 → Rat | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1

/-- 例4 (実行不能): max x₁ + x₂  s.t.  x₁ + x₂ ≤ 2, -x₁ - x₂ ≤ -5, x ≥ 0 -/
def lp4A : Fin 2 → Fin 2 → Rat
  | ⟨0, _⟩, ⟨0, _⟩ => 1  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => -1 | ⟨1, _⟩, ⟨1, _⟩ => -1
def lp4b : Fin 2 → Rat | ⟨0, _⟩ => 2 | ⟨1, _⟩ => -5
def lp4c : Fin 2 → Rat | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1

#eval s!"Farkas LP 1: {formatLPSolution (solveLPByFarkas lp1A lp1b lp1c)}"
#eval s!"Farkas LP 2: {formatLPSolution (solveLPByFarkas lp2A lp2b lp2c)}"
#eval s!"Farkas LP 3: {formatLPSolution (solveLPByFarkas lp3A lp3b lp3c)}"
#eval s!"Farkas LP 4: {formatLPSolution (solveLPByFarkas lp4A lp4b lp4c)}"

#guard
  match solveLPByFarkas lp1A lp1b lp1c with
  | .optimal x y _ _ _ _ => vecToList x == [1, 3] && dotFin lp1c x == 9 && dotFin lp1b y == 9
  | _ => false

#guard
  match solveLPByFarkas lp2A lp2b lp2c with
  | .optimal x y _ _ _ _ =>
    vecToList x == [(9 : Rat) / 5, (7 : Rat) / 5] &&
    dotFin lp2c x == (62 : Rat) / 5 &&
    dotFin lp2b y == (62 : Rat) / 5
  | _ => false

#guard
  match solveLPByFarkas lp3A lp3b lp3c with
  | .unbounded _ _ _ _ => true
  | _ => false

#guard
  match solveLPByFarkas lp4A lp4b lp4c with
  | .infeasible _ _ => true
  | _ => false

end Examples

end Farkas
