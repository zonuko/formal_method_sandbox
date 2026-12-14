import LeanSandbox.Simplex

/-!
# シンプレクス法の形式証明 (Formal Proof of Soundness)

[Simplex.lean](LeanSandbox/Simplex.lean) に実装された二段階シンプレクス法 `Simplex.solve` に対して、
以下の 3 つのエンドツーエンド健全性定理を `sorry` なしで証明します。

1. **最適性の健全性 (`solve_optimal_sound`)**:
   `solve prob = .optimal sol val` ならば、`sol` は元の問題 `prob` の実行可能解であり、
   目的関数値は `val` に一致し、他のすべての実行可能解に対して大域的に最適である。
2. **非有界性の健全性 (`solve_unbounded_sound`)**:
   `solve prob = .unbounded` ならば、任意の上界（最小化では下界）を超える実行可能解が存在する。
3. **実行不能性の健全性 (`solve_infeasible_sound`)**:
   `solve prob = .infeasible` ならば、元の問題 `prob` には実行可能解が 1 つも存在しない。
-/

namespace Simplex

/-! ## 1. 有理数 (`Rat`) と配列 (`Array`) の補助補題 -/

section Helpers

theorem rat_le_of_not_lt {a b : Rat} (h : ¬ a < b) : b ≤ a :=
  Rat.not_lt.mp h

theorem rat_lt_of_not_le {a b : Rat} (h : ¬ a ≤ b) : b < a :=
  Rat.not_le.mp h

theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  apply rat_lt_of_not_le
  intro hca
  have hba : b ≤ a := Rat.le_trans h2 hca
  exact (Rat.not_le.mpr h1) hba

theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  apply rat_lt_of_not_le
  intro hca
  have hcb : c ≤ b := Rat.le_trans hca h1
  exact (Rat.not_le.mpr h2) hcb

theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  rat_lt_of_lt_of_le h1 (Rat.le_of_lt h2)

theorem rat_lt_irrefl {a : Rat} : ¬ a < a := by
  intro h
  exact (Rat.not_le.mpr h) (Rat.le_refl)

theorem rat_ne_of_gt {a b : Rat} (h : b < a) : a ≠ b := by
  intro heq
  subst heq
  exact rat_lt_irrefl h

theorem rat_ne_of_lt {a b : Rat} (h : a < b) : a ≠ b := by
  intro heq
  subst heq
  exact rat_lt_irrefl h

theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have hac : a + c ≤ a + d := (Rat.add_le_add_left).mpr h2
  have had : a + d ≤ b + d := by
    rw [Rat.add_comm a d, Rat.add_comm b d]
    exact (Rat.add_le_add_left).mpr h1
  exact Rat.le_trans hac had

theorem rat_add_lt_add_left {a b c : Rat} (h : a < b) : c + a < c + b := by
  apply rat_lt_of_not_le
  intro hle
  have hba : b ≤ a := (Rat.add_le_add_left).mp hle
  exact (Rat.not_le.mpr h) hba

theorem rat_sub_nonneg {a b : Rat} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have := (Rat.add_le_add_left (c := b)).mpr h
    have h1 : b + 0 = b := Rat.add_zero b
    have h2 : b + (a - b) = a := by grind
    rw [h1, h2] at this
    exact this
  · intro h
    have := (Rat.add_le_add_left (c := -b)).mpr h
    have h1 : -b + b = 0 := by grind
    have h2 : -b + a = a - b := by grind
    rw [h1, h2] at this
    exact this

theorem rat_neg_nonneg {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 : 0 ≤ 0 - a := rat_sub_nonneg.mpr h
  have h2 : (0 : Rat) - a = -a := by grind
  rw [h2] at h1
  exact h1

theorem rat_neg_pos {a : Rat} (h : a < 0) : 0 < -a := by
  have h1 : -a + a < -a + 0 := rat_add_lt_add_left h
  have h2 : -a + a = 0 := by grind
  have h3 : -a + 0 = -a := Rat.add_zero (-a)
  rw [h2, h3] at h1
  exact h1

theorem rat_neg_le_neg {a b : Rat} (h : a ≤ b) : -b ≤ -a := by
  have h1 : 0 ≤ b - a := rat_sub_nonneg.mpr h
  have h2 : -a - (-b) = b - a := by grind
  rw [← h2] at h1
  exact rat_sub_nonneg.mp h1

theorem rat_neg_lt_neg {a b : Rat} (h : a < b) : -b < -a := by
  apply rat_lt_of_not_le
  intro hle
  have hba := rat_neg_le_neg hle
  rw [Rat.neg_neg, Rat.neg_neg] at hba
  exact (Rat.not_le.mpr h) hba

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

theorem rat_div_mul_cancel {a b : Rat} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm b⁻¹ b, Rat.mul_inv_cancel b hb, Rat.mul_one]

theorem rat_mul_div_cancel {a b : Rat} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [Rat.mul_comm, rat_div_mul_cancel hb]

theorem rat_div_self {a : Rat} (ha : a ≠ 0) : a / a = 1 := by
  rw [Rat.div_def, Rat.mul_inv_cancel a ha]

theorem rat_zero_div {a : Rat} : (0 : Rat) / a = 0 := by
  rw [Rat.div_def, Rat.zero_mul]

theorem rat_add_div {a b c : Rat} : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]

theorem rat_mul_div_assoc {a b c : Rat} : (a * b) / c = (a / c) * b := by
  rw [Rat.div_def, Rat.div_def]
  grind

theorem rat_le_of_div_le {a b c : Rat} (hb : 0 < b) (h : c ≤ a / b) : c * b ≤ a := by
  have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hb)
  rw [rat_div_mul_cancel (rat_ne_of_gt hb)] at h1
  exact h1

theorem rat_add_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have := rat_add_le_add ha hb
  rw [Rat.add_zero] at this
  exact this

theorem rat_le_antisymm {a b : Rat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  Rat.le_antisymm h1 h2

/-- 配列の `getD` に関する補助補題 -/
theorem getD_eq_getElem {α : Type} (arr : Array α) (i : Nat) (d : α) (h : i < arr.size) :
    arr.getD i d = arr[i] := by
  simp [Array.getD, h]

theorem getD_of_ge {α : Type} (arr : Array α) (i : Nat) (d : α) (h : arr.size ≤ i) :
    arr.getD i d = d := by
  have hnot : ¬ i < arr.size := Nat.not_lt.mpr h
  simp [Array.getD, hnot]

theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Nat) (d : α) (h : i < n) :
    (Array.ofFn f).getD i d = f ⟨i, h⟩ := by
  simp [Array.getD, h]

theorem scaleRow_size (row : Array Rat) (c : Rat) : (scaleRow row c).size = row.size := by
  simp [scaleRow]

theorem subScaledRow_size (row refRow : Array Rat) (factor : Rat) :
    (subScaledRow row refRow factor).size = row.size := by
  simp [subScaledRow]

theorem scaleRow_getD (row : Array Rat) (c : Rat) (j : Nat) (h : j < row.size) :
    (scaleRow row c).getD j 0 = row.getD j 0 / c := by
  rw [scaleRow, getD_ofFn _ j 0 h, getD_eq_getElem row j 0 h]
  rfl

theorem subScaledRow_getD (row refRow : Array Rat) (factor : Rat) (j : Nat) (h : j < row.size) :
    (subScaledRow row refRow factor).getD j 0 = row.getD j 0 - factor * refRow.getD j 0 := by
  rw [subScaledRow, getD_ofFn _ j 0 h, getD_eq_getElem row j 0 h]
  rfl

end Helpers

/-! ## 2. 内積 `dot` の定義と線形性 -/

/-- 長さ `n` の内積 `∑_{j=0}^{n-1} coeffs[j] * x(j)` -/
def dot (coeffs : Array Rat) (x : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k + 1 => dot coeffs x k + coeffs.getD k 0 * x k

theorem dot_congr {a b : Array Rat} {x y : Nat → Rat} {n : Nat}
    (ha : ∀ j < n, a.getD j 0 = b.getD j 0)
    (hx : ∀ j < n, x j = y j) :
    dot a x n = dot b y n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [dot]
    rw [ih (fun j hj => ha j (Nat.lt_succ_of_lt hj)) (fun j hj => hx j (Nat.lt_succ_of_lt hj))]
    rw [ha k (Nat.lt_succ_self k), hx k (Nat.lt_succ_self k)]

theorem dot_eq_zero {a : Array Rat} {x : Nat → Rat} {n : Nat}
    (hzero : ∀ j < n, a.getD j 0 * x j = 0) :
    dot a x n = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [dot]
    rw [ih (fun j hj => hzero j (Nat.lt_succ_of_lt hj)), hzero m (Nat.lt_succ_self m), Rat.add_zero]

theorem dot_zero_vec (a : Array Rat) (n : Nat) :
    dot a (fun _ => 0) n = 0 :=
  dot_eq_zero (fun _ _ => Rat.mul_zero _)

theorem dot_scaleRow (row : Array Rat) (c : Rat) (x : Nat → Rat) (n : Nat)
    (hn : n ≤ row.size) :
    dot (scaleRow row c) x n = dot row x n / c := by
  induction n with
  | zero =>
    simp only [dot]
    exact rat_zero_div.symm
  | succ k ih =>
    have hk : k < row.size := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hn
    simp only [dot]
    rw [ih (Nat.le_of_lt hk), scaleRow_getD row c k hk, rat_add_div, rat_mul_div_assoc]

theorem dot_subScaledRow (row refRow : Array Rat) (factor : Rat) (x : Nat → Rat) (n : Nat)
    (hn : n ≤ row.size) :
    dot (subScaledRow row refRow factor) x n = dot row x n - factor * dot refRow x n := by
  induction n with
  | zero =>
    simp only [dot]
    grind
  | succ k ih =>
    have hk : k < row.size := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hn
    simp only [dot]
    rw [ih (Nat.le_of_lt hk), subScaledRow_getD row refRow factor k hk]
    grind

theorem dot_neg_map (coeffs : Array Rat) (x : Nat → Rat) (n : Nat) (hn : n ≤ coeffs.size) :
    dot (coeffs.map (- ·)) x n = - dot coeffs x n := by
  induction n with
  | zero =>
    simp only [dot]
    grind
  | succ k ih =>
    have hk : k < coeffs.size := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hn
    simp only [dot]
    rw [ih (Nat.le_of_lt hk)]
    rw [getD_eq_getElem (coeffs.map (- ·)) k 0 (by simp [hk]), Array.getElem_map]
    rw [getD_eq_getElem coeffs k 0 hk]
    grind

theorem dot_nonneg {a : Array Rat} {x : Nat → Rat} {n : Nat}
    (ha : ∀ j < n, 0 ≤ a.getD j 0)
    (hx : ∀ j < n, 0 ≤ x j) :
    0 ≤ dot a x n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ k ih =>
    simp only [dot]
    exact rat_add_nonneg
      (ih (fun j hj => ha j (Nat.lt_succ_of_lt hj)) (fun j hj => hx j (Nat.lt_succ_of_lt hj)))
      (Rat.mul_nonneg (ha k (Nat.lt_succ_self k)) (hx k (Nat.lt_succ_self k)))

theorem dot_add_vec (a : Array Rat) (x y : Nat → Rat) (n : Nat) :
    dot a (fun j => x j + y j) n = dot a x n + dot a y n := by
  induction n with
  | zero =>
    simp only [dot]
    grind
  | succ k ih =>
    simp only [dot, ih]
    grind

theorem dot_scale_vec (a : Array Rat) (t : Rat) (x : Nat → Rat) (n : Nat) :
    dot a (fun j => t * x j) n = t * dot a x n := by
  induction n with
  | zero =>
    simp only [dot]
    grind
  | succ k ih =>
    simp only [dot, ih]
    grind

theorem dot_single {a : Array Rat} {x : Nat → Rat} {n k : Nat} (hk : k < n)
    (hzero : ∀ j < n, j ≠ k → a.getD j 0 * x j = 0) :
    dot a x n = a.getD k 0 * x k := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [dot]
    by_cases hkm : k = m
    · subst hkm
      have hprev : dot a x k = 0 :=
        dot_eq_zero (fun j hj => hzero j (Nat.lt_succ_of_lt hj) (by omega))
      rw [hprev, Rat.zero_add]
    · have hklt : k < m := by omega
      have hterm := hzero m (Nat.lt_succ_self m) (Ne.symm hkm)
      rw [hterm, Rat.add_zero]
      exact ih hklt (fun j hj hjk => hzero j (Nat.lt_succ_of_lt hj) hjk)

theorem dot_eq_of_zero_above {a : Array Rat} {x : Nat → Rat} {k n : Nat} (hkn : k ≤ n)
    (hzero : ∀ j, k ≤ j → j < n → x j = 0) :
    dot a x n = dot a x k := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ m ih =>
    by_cases hkm : k = m + 1
    · subst hkm; rfl
    · have hle : k ≤ m := by omega
      simp only [dot]
      rw [hzero m hle (Nat.lt_succ_self m), Rat.mul_zero, Rat.add_zero]
      exact ih hle (fun j h1 h2 => hzero j h1 (Nat.lt_succ_of_lt h2))

/-! ## 3. タブローの仕様と不変条件 -/

/-- タブローのサイズ整合性 -/
structure WellFormed (tab : Tableau) : Prop where
  basis_size : tab.basis.size = tab.constraints.size
  obj_size : tab.objRow.size = tab.numVars + 1
  row_size : ∀ i < tab.constraints.size, (tab.constraints.getD i #[]).size = tab.numVars + 1
  basis_lt : ∀ i < tab.basis.size, tab.basis.getD i 0 < tab.numVars

/-- タブローの正規基底形式（各基底変数の列が単位ベクトルで、目的行係数が 0） -/
structure CanonicalBasis (tab : Tableau) : Prop where
  unit_col : ∀ i < tab.constraints.size, ∀ k < tab.constraints.size,
    (tab.constraints.getD k #[]).getD (tab.basis.getD i 0) 0 = if k = i then 1 else 0
  obj_zero : ∀ i < tab.constraints.size,
    tab.objRow.getD (tab.basis.getD i 0) 0 = 0

/-- すべての制約行の右辺値が非負（主実行可能） -/
def PrimalFeasible (tab : Tableau) : Prop :=
  ∀ i < tab.constraints.size, 0 ≤ (tab.constraints.getD i #[]).getD tab.numVars 0

/-- 変数割り当て `v` がタブローのすべての制約方程式を満たす -/
def SatisfiesTableau (tab : Tableau) (v : Nat → Rat) : Prop :=
  ∀ i < tab.constraints.size,
    dot (tab.constraints.getD i #[]) v tab.numVars =
      (tab.constraints.getD i #[]).getD tab.numVars 0

/-- タブローが表す目的関数値: `z(v) = z_0 - ∑ r_j v_j` -/
def tableauObjVal (tab : Tableau) (v : Nat → Rat) : Rat :=
  tab.objRow.getD tab.numVars 0 - dot tab.objRow v tab.numVars

/-- 正規基底タブローの不変条件まとめ -/
structure ValidTableau (tab : Tableau) : Prop where
  wf : WellFormed tab
  canon : CanonicalBasis tab
  primal : PrimalFeasible tab

/-- `CanonicalBasis` から、異なる行の基底変数は相異なる -/
theorem basis_nodup {tab : Tableau} (hc : CanonicalBasis tab)
    {i k : Nat} (hi : i < tab.constraints.size) (hk : k < tab.constraints.size)
    (heq : tab.basis.getD i 0 = tab.basis.getD k 0) : i = k := by
  by_cases h : i = k
  · exact h
  · exfalso
    have h1 := hc.unit_col i hi k hk
    have h2 := hc.unit_col k hk k hk
    rw [heq] at h1
    simp [Ne.symm h] at h1
    simp at h2
    rw [h1] at h2
    exact absurd h2 (by decide)

/-! ## 4. 現在の基底解 `basicSolution` の性質 -/

theorem lookupBasicValAux_eq_rhs {tab : Tableau} (hc : CanonicalBasis tab)
    {r start rem : Nat} (hsum : start + rem = tab.constraints.size)
    (hr1 : start ≤ r) (hr2 : r < tab.constraints.size) :
    lookupBasicValAux tab (tab.basis.getD r 0) start rem =
      (tab.constraints.getD r #[]).getD tab.numVars 0 := by
  induction rem generalizing start with
  | zero => omega
  | succ m ih =>
    simp only [lookupBasicValAux]
    by_cases heq : tab.basis.getD start 0 == tab.basis.getD r 0
    · simp only [heq, ↓reduceIte]
      have hbeq : tab.basis.getD start 0 = tab.basis.getD r 0 := eq_of_beq heq
      have hsr : start = r := basis_nodup hc (by omega) hr2 hbeq
      subst hsr; rfl
    · simp only [heq]
      have hne : start ≠ r := by
        intro h; subst h; exact heq (by simp)
      exact ih (start := start + 1) (by omega) (by omega)

theorem lookupBasicValAux_eq_zero {tab : Tableau} {j start rem : Nat}
    (hnot : ∀ i, start ≤ i → i < start + rem → tab.basis.getD i 0 ≠ j) :
    lookupBasicValAux tab j start rem = 0 := by
  induction rem generalizing start with
  | zero => rfl
  | succ m ih =>
    simp only [lookupBasicValAux]
    have hne : tab.basis.getD start 0 ≠ j := hnot start (Nat.le_refl _) (by omega)
    have hbeq : (tab.basis.getD start 0 == j) = false := beq_false_of_ne hne
    simp only [hbeq]
    exact ih (start := start + 1) (fun i h1 h2 => hnot i (by omega) (by omega))

theorem basicSolution_at_basis {tab : Tableau} (hwf : WellFormed tab) (hc : CanonicalBasis tab)
    {r : Nat} (hr : r < tab.constraints.size) :
    basicSolution tab (tab.basis.getD r 0) = (tab.constraints.getD r #[]).getD tab.numVars 0 := by
  unfold basicSolution
  rw [hwf.basis_size]
  exact lookupBasicValAux_eq_rhs hc (by omega) (Nat.zero_le r) hr

theorem basicSolution_nonbasic {tab : Tableau} (hwf : WellFormed tab) {j : Nat}
    (hnot : ∀ i < tab.constraints.size, tab.basis.getD i 0 ≠ j) :
    basicSolution tab j = 0 := by
  unfold basicSolution
  rw [hwf.basis_size]
  exact lookupBasicValAux_eq_zero (fun i _ hi => hnot i (by omega))

theorem basicSolution_nonneg {tab : Tableau} (hv : ValidTableau tab) (j : Nat) :
    0 ≤ basicSolution tab j := by
  by_cases h : ∃ i < tab.constraints.size, tab.basis.getD i 0 = j
  · rcases h with ⟨i, hi, heq⟩
    rw [← heq, basicSolution_at_basis hv.wf hv.canon hi]
    exact hv.primal i hi
  · have hnot : ∀ i < tab.constraints.size, tab.basis.getD i 0 ≠ j := by
      intro i hi heq; exact h ⟨i, hi, heq⟩
    rw [basicSolution_nonbasic hv.wf hnot]
    exact Rat.le_refl

theorem basicSolution_satisfies {tab : Tableau} (hv : ValidTableau tab) :
    SatisfiesTableau tab (basicSolution tab) := by
  intro i hi
  have hbi : tab.basis.getD i 0 < tab.numVars := by
    apply hv.wf.basis_lt i
    rw [hv.wf.basis_size]; exact hi
  rw [dot_single hbi]
  · rw [hv.canon.unit_col i hi i hi]
    simp only [↓reduceIte, Rat.one_mul]
    exact basicSolution_at_basis hv.wf hv.canon hi
  · intro j _ hne
    by_cases h : ∃ k < tab.constraints.size, tab.basis.getD k 0 = j
    · rcases h with ⟨k, hk, heq⟩
      have hki : k ≠ i := by
        intro h'; subst h'; exact hne heq.symm
      rw [← heq, hv.canon.unit_col k hk i hi]
      simp [Ne.symm hki]
    · have hnot : ∀ k < tab.constraints.size, tab.basis.getD k 0 ≠ j := by
        intro k hk heq; exact h ⟨k, hk, heq⟩
      rw [basicSolution_nonbasic hv.wf hnot, Rat.mul_zero]

theorem basicSolution_objVal {tab : Tableau} (hv : ValidTableau tab) :
    tableauObjVal tab (basicSolution tab) = tab.objRow.getD tab.numVars 0 := by
  unfold tableauObjVal
  have hzero : dot tab.objRow (basicSolution tab) tab.numVars = 0 := by
    apply dot_eq_zero
    intro j _
    by_cases h : ∃ k < tab.constraints.size, tab.basis.getD k 0 = j
    · rcases h with ⟨k, hk, heq⟩
      rw [← heq, hv.canon.obj_zero k hk, Rat.zero_mul]
    · have hnot : ∀ k < tab.constraints.size, tab.basis.getD k 0 ≠ j := by
        intro k hk heq; exact h ⟨k, hk, heq⟩
      rw [basicSolution_nonbasic hv.wf hnot, Rat.mul_zero]
  rw [hzero]
  grind

/-! ## 5. `findEnteringCol` と `findLeavingRow` の仕様補題 -/

theorem findEnteringColAux_none {objRow : Array Rat} {start rem : Nat}
    (h : findEnteringColAux objRow start rem = none) :
    ∀ j, start ≤ j → j < start + rem → 0 ≤ objRow.getD j 0 := by
  induction rem generalizing start with
  | zero => intro j h1 h2; omega
  | succ m ih =>
    simp only [findEnteringColAux] at h
    split at h
    · contradiction
    · rename_i hnot
      intro j h1 h2
      by_cases hj : j = start
      · subst hj; exact rat_le_of_not_lt hnot
      · exact ih h j (by omega) (by omega)

theorem findEnteringColAux_some {objRow : Array Rat} {start rem col : Nat}
    (h : findEnteringColAux objRow start rem = some col) :
    start ≤ col ∧ col < start + rem ∧ objRow.getD col 0 < 0 := by
  induction rem generalizing start with
  | zero => simp [findEnteringColAux] at h
  | succ m ih =>
    simp only [findEnteringColAux] at h
    split at h
    · rename_i hlt
      injection h with hcol
      subst hcol
      exact ⟨Nat.le_refl _, by omega, hlt⟩
    · have ⟨h1, h2, h3⟩ := ih h
      exact ⟨by omega, by omega, h3⟩

theorem findEnteringCol_none {tab : Tableau} (h : findEnteringCol tab = none) :
    ∀ j < tab.numVars, 0 ≤ tab.objRow.getD j 0 := fun j hj =>
  findEnteringColAux_none h j (Nat.zero_le j) (by omega)

theorem findEnteringCol_some {tab : Tableau} {col : Nat} (h : findEnteringCol tab = some col) :
    col < tab.numVars ∧ tab.objRow.getD col 0 < 0 := by
  have ⟨_, h2, h3⟩ := findEnteringColAux_some h
  exact ⟨by omega, h3⟩

/-- `findLeavingRowAux` の不変条件 -/
private def BestInv (tab : Tableau) (pivotCol limit : Nat) : Option (Nat × Rat × Nat) → Prop
  | none =>
    ∀ i < limit, (tab.constraints.getD i #[]).getD pivotCol 0 ≤ 0
  | some (r, ratio, _) =>
    r < limit ∧
    0 < (tab.constraints.getD r #[]).getD pivotCol 0 ∧
    ratio = (tab.constraints.getD r #[]).getD tab.numVars 0 /
            (tab.constraints.getD r #[]).getD pivotCol 0 ∧
    ∀ i < limit, 0 < (tab.constraints.getD i #[]).getD pivotCol 0 →
      ratio ≤ (tab.constraints.getD i #[]).getD tab.numVars 0 /
              (tab.constraints.getD i #[]).getD pivotCol 0

private def leavingStep (tab : Tableau) (pivotCol i : Nat)
    (best : Option (Nat × Rat × Nat)) : Option (Nat × Rat × Nat) :=
  let row := tab.constraints.getD i #[]
  let a := row.getD pivotCol 0
  if a > 0 then
    let ratio := row.getD tab.numVars 0 / a
    let bVar := tab.basis.getD i 0
    match best with
    | none => some (i, ratio, bVar)
    | some (_, bestRatio, bestBasisVar) =>
      if ratio < bestRatio || (ratio == bestRatio && bVar < bestBasisVar) then
        some (i, ratio, bVar)
      else
        best
  else
    best

private theorem leavingStep_preserves {tab : Tableau} {pivotCol start : Nat}
    {best : Option (Nat × Rat × Nat)}
    (hinv : BestInv tab pivotCol start best) :
    BestInv tab pivotCol (start + 1) (leavingStep tab pivotCol start best) := by
  unfold leavingStep
  by_cases hpos : (tab.constraints.getD start #[]).getD pivotCol 0 > 0
  · simp only [hpos, ↓reduceIte]
    cases best with
    | none =>
      refine ⟨Nat.lt_succ_self start, hpos, rfl, ?_⟩
      intro i hi hai
      by_cases his : i = start
      · subst his; exact Rat.le_refl
      · exfalso
        exact (Rat.not_le.mpr hai) (hinv i (by omega))
    | some val =>
      rcases val with ⟨br, bratio, bb⟩
      rcases hinv with ⟨hbr, hba, hbratio, hbmin⟩
      dsimp only
      let curRatio := (tab.constraints.getD start #[]).getD tab.numVars 0 /
                      (tab.constraints.getD start #[]).getD pivotCol 0
      let curBVar := tab.basis.getD start 0
      change BestInv tab pivotCol (start + 1)
        (if (curRatio < bratio || (curRatio == bratio && curBVar < bb)) = true then
          some (start, curRatio, curBVar)
        else some (br, bratio, bb))
      by_cases hcond : (curRatio < bratio || (curRatio == bratio && curBVar < bb)) = true
      · simp only [hcond, ↓reduceIte]
        have hle_best : curRatio ≤ bratio := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          rcases hcond with hlt | ⟨heq, _⟩
          · exact Rat.le_of_lt hlt
          · rw [heq]; exact Rat.le_refl
        refine ⟨Nat.lt_succ_self start, hpos, rfl, ?_⟩
        intro i hi hai
        by_cases his : i = start
        · subst his; exact Rat.le_refl
        · exact Rat.le_trans hle_best (hbmin i (by omega) hai)
      · simp only [hcond]
        have hbest_le : bratio ≤ curRatio := by
          apply rat_le_of_not_lt
          intro hlt
          apply hcond
          simp [hlt]
        refine ⟨Nat.lt_succ_of_lt hbr, hba, hbratio, ?_⟩
        intro i hi hai
        by_cases his : i = start
        · subst his; exact hbest_le
        · exact hbmin i (by omega) hai
  · simp only [hpos, ↓reduceIte]
    have hle0 : (tab.constraints.getD start #[]).getD pivotCol 0 ≤ 0 :=
      rat_le_of_not_lt hpos
    cases best with
    | none =>
      intro i hi
      by_cases his : i = start
      · subst his; exact hle0
      · exact hinv i (by omega)
    | some val =>
      rcases val with ⟨br, bratio, bb⟩
      rcases hinv with ⟨hbr, hba, hbratio, hbmin⟩
      refine ⟨Nat.lt_succ_of_lt hbr, hba, hbratio, ?_⟩
      intro i hi hai
      by_cases his : i = start
      · subst his; exfalso; exact (Rat.not_le.mpr hai) hle0
      · exact hbmin i (by omega) hai

theorem findLeavingRowAux_spec {tab : Tableau} {pivotCol start rem : Nat}
    {best : Option (Nat × Rat × Nat)}
    (hinv : BestInv tab pivotCol start best) :
    match findLeavingRowAux tab pivotCol start rem best with
    | none =>
      ∀ i < start + rem, (tab.constraints.getD i #[]).getD pivotCol 0 ≤ 0
    | some r =>
      r < start + rem ∧
      0 < (tab.constraints.getD r #[]).getD pivotCol 0 ∧
      ∀ i < start + rem, 0 < (tab.constraints.getD i #[]).getD pivotCol 0 →
        (tab.constraints.getD r #[]).getD tab.numVars 0 /
          (tab.constraints.getD r #[]).getD pivotCol 0 ≤
        (tab.constraints.getD i #[]).getD tab.numVars 0 /
          (tab.constraints.getD i #[]).getD pivotCol 0 := by
  induction rem generalizing start best with
  | zero =>
    simp only [findLeavingRowAux, Nat.add_zero]
    cases best with
    | none => exact hinv
    | some val =>
      rcases val with ⟨r, ratio, bVar⟩
      rcases hinv with ⟨hr, ha, hratio, hmin⟩
      simp only [Option.map_some]
      exact ⟨hr, ha, fun i hi hai => by rw [← hratio]; exact hmin i hi hai⟩
  | succ m ih =>
    have heq_step : findLeavingRowAux tab pivotCol start (m + 1) best =
        findLeavingRowAux tab pivotCol (start + 1) m (leavingStep tab pivotCol start best) := rfl
    rw [heq_step]
    have hres := ih (leavingStep_preserves hinv)
    have hadd : start + 1 + m = start + (m + 1) := by omega
    rw [hadd] at hres
    exact hres

theorem findLeavingRow_none {tab : Tableau} {pivotCol : Nat}
    (h : findLeavingRow tab pivotCol = none) :
    ∀ i < tab.constraints.size, (tab.constraints.getD i #[]).getD pivotCol 0 ≤ 0 := by
  have hspec := findLeavingRowAux_spec (tab := tab) (pivotCol := pivotCol)
    (start := 0) (rem := tab.constraints.size) (best := none) (by intro i hi; omega)
  unfold findLeavingRow at h
  rw [h] at hspec
  simpa using hspec

theorem findLeavingRow_some {tab : Tableau} {pivotCol pivotRow : Nat}
    (h : findLeavingRow tab pivotCol = some pivotRow) :
    pivotRow < tab.constraints.size ∧
    0 < (tab.constraints.getD pivotRow #[]).getD pivotCol 0 ∧
    ∀ i < tab.constraints.size, 0 < (tab.constraints.getD i #[]).getD pivotCol 0 →
      (tab.constraints.getD pivotRow #[]).getD tab.numVars 0 /
        (tab.constraints.getD pivotRow #[]).getD pivotCol 0 ≤
      (tab.constraints.getD i #[]).getD tab.numVars 0 /
        (tab.constraints.getD i #[]).getD pivotCol 0 := by
  have hspec := findLeavingRowAux_spec (tab := tab) (pivotCol := pivotCol)
    (start := 0) (rem := tab.constraints.size) (best := none) (by intro i hi; omega)
  unfold findLeavingRow at h
  rw [h] at hspec
  simpa using hspec

/-! ## 6. ピボット操作の不変条件保存定理 -/

theorem pivot_numVars (tab : Tableau) (r c : Nat) :
    (pivot tab r c).numVars = tab.numVars := rfl

theorem pivot_constraints_size (tab : Tableau) (r c : Nat) :
    (pivot tab r c).constraints.size = tab.constraints.size := by
  simp [pivot]

theorem pivot_basis_size (tab : Tableau) (r c : Nat) :
    (pivot tab r c).basis.size = tab.basis.size := by
  simp [pivot]

theorem pivot_row_eq {tab : Tableau} {r c i : Nat} (hi : i < tab.constraints.size) :
    (pivot tab r c).constraints.getD i #[] =
      if i = r then
        scaleRow (tab.constraints.getD r #[]) ((tab.constraints.getD r #[]).getD c 0)
      else
        subScaledRow (tab.constraints.getD i #[])
          (scaleRow (tab.constraints.getD r #[]) ((tab.constraints.getD r #[]).getD c 0))
          ((tab.constraints.getD i #[]).getD c 0) := by
  unfold pivot
  dsimp only
  rw [getD_ofFn _ i #[] hi]
  simp only [beq_iff_eq]
  rw [getD_eq_getElem tab.constraints i #[] hi]
  rfl

theorem pivot_basis_eq {tab : Tableau} {r c i : Nat} (hi : i < tab.basis.size) :
    (pivot tab r c).basis.getD i 0 = if i = r then c else tab.basis.getD i 0 := by
  unfold pivot
  dsimp only
  rw [getD_ofFn _ i 0 hi]
  simp only [beq_iff_eq]
  rw [getD_eq_getElem tab.basis i 0 hi]
  rfl

theorem pivot_wellFormed {tab : Tableau} (hwf : WellFormed tab) {r c : Nat}
    (hr : r < tab.constraints.size) (hc : c < tab.numVars) :
    WellFormed (pivot tab r c) where
  basis_size := by rw [pivot_basis_size, pivot_constraints_size, hwf.basis_size]
  obj_size := by simp [pivot, subScaledRow_size, hwf.obj_size]
  row_size := by
    intro i hi
    rw [pivot_constraints_size] at hi
    rw [pivot_row_eq hi, pivot_numVars]
    by_cases hir : i = r
    · simp only [hir, ↓reduceIte, scaleRow_size]
      exact hwf.row_size r hr
    · simp only [hir, ↓reduceIte, subScaledRow_size]
      exact hwf.row_size i hi
  basis_lt := by
    intro i hi
    rw [pivot_basis_size] at hi
    rw [pivot_basis_eq hi, pivot_numVars]
    by_cases hir : i = r
    · simp only [hir, ↓reduceIte]; exact hc
    · simp only [hir, ↓reduceIte]; exact hwf.basis_lt i hi

theorem pivot_entry_eq {tab : Tableau} (hwf : WellFormed tab) {r c i j : Nat}
    (hr : r < tab.constraints.size) (hi : i < tab.constraints.size) (hj : j < tab.numVars + 1) :
    ((pivot tab r c).constraints.getD i #[]).getD j 0 =
      let pv := (tab.constraints.getD r #[]).getD c 0
      let normJ := (tab.constraints.getD r #[]).getD j 0 / pv
      if i = r then normJ
      else (tab.constraints.getD i #[]).getD j 0 - (tab.constraints.getD i #[]).getD c 0 * normJ := by
  rw [pivot_row_eq hi]
  have hrsize : (tab.constraints.getD r #[]).size = tab.numVars + 1 := hwf.row_size r hr
  have hisize : (tab.constraints.getD i #[]).size = tab.numVars + 1 := hwf.row_size i hi
  have hjr : j < (tab.constraints.getD r #[]).size := by omega
  have hji : j < (tab.constraints.getD i #[]).size := by omega
  by_cases hir : i = r
  · simp only [hir, ↓reduceIte]
    exact scaleRow_getD _ _ j hjr
  · simp only [hir, ↓reduceIte]
    rw [subScaledRow_getD _ _ _ j hji, scaleRow_getD _ _ j hjr]

theorem pivot_obj_entry_eq {tab : Tableau} (hwf : WellFormed tab) {r c j : Nat}
    (hr : r < tab.constraints.size) (hj : j < tab.numVars + 1) :
    (pivot tab r c).objRow.getD j 0 =
      let pv := (tab.constraints.getD r #[]).getD c 0
      let normJ := (tab.constraints.getD r #[]).getD j 0 / pv
      tab.objRow.getD j 0 - tab.objRow.getD c 0 * normJ := by
  unfold pivot
  dsimp only
  have hrsize : (tab.constraints.getD r #[]).size = tab.numVars + 1 := hwf.row_size r hr
  have hosize : tab.objRow.size = tab.numVars + 1 := hwf.obj_size
  rw [subScaledRow_getD _ _ _ j (by omega), scaleRow_getD _ _ j (by omega)]

/-- ピボットは正規基底形式 `CanonicalBasis` を保存する -/
theorem pivot_canonical {tab : Tableau} (hwf : WellFormed tab) (hcan : CanonicalBasis tab)
    {r c : Nat} (hr : r < tab.constraints.size) (hc : c < tab.numVars)
    (hpv : (tab.constraints.getD r #[]).getD c 0 ≠ 0) :
    CanonicalBasis (pivot tab r c) where
  unit_col := by
    intro i hi k hk
    rw [pivot_constraints_size] at hi hk
    have hib : i < tab.basis.size := by rw [hwf.basis_size]; exact hi
    rw [pivot_basis_eq hib]
    by_cases hir : i = r
    · subst hir
      simp only [↓reduceIte]
      rw [pivot_entry_eq hwf hr hk (by omega)]
      simp only [rat_div_self hpv]
      by_cases hkr : k = i
      · simp only [hkr, ↓reduceIte]
      · simp only [hkr, ↓reduceIte]; grind
    · simp only [hir, ↓reduceIte]
      have hbi : tab.basis.getD i 0 < tab.numVars := hwf.basis_lt i hib
      rw [pivot_entry_eq hwf hr hk (by omega)]
      have hr0 : (tab.constraints.getD r #[]).getD (tab.basis.getD i 0) 0 = 0 := by
        rw [hcan.unit_col i hi r hr]
        simp [Ne.symm hir]
      simp only [hr0, rat_zero_div, Rat.mul_zero]
      by_cases hkr : k = r
      · subst hkr
        simp only [↓reduceIte, Ne.symm hir]
      · simp only [hkr, ↓reduceIte]
        rw [hcan.unit_col i hi k hk]
        grind
  obj_zero := by
    intro i hi
    rw [pivot_constraints_size] at hi
    have hib : i < tab.basis.size := by rw [hwf.basis_size]; exact hi
    rw [pivot_basis_eq hib]
    by_cases hir : i = r
    · simp only [hir, ↓reduceIte]
      rw [pivot_obj_entry_eq hwf hr (by omega)]
      simp only [rat_div_self hpv]
      grind
    · simp only [hir, ↓reduceIte]
      have hbi : tab.basis.getD i 0 < tab.numVars := hwf.basis_lt i hib
      rw [pivot_obj_entry_eq hwf hr (by omega)]
      have hr0 : (tab.constraints.getD r #[]).getD (tab.basis.getD i 0) 0 = 0 := by
        rw [hcan.unit_col i hi r hr]
        simp [Ne.symm hir]
      simp only [hr0, rat_zero_div, hcan.obj_zero i hi]
      grind

/-- ピボットは制約方程式の解集合を完全に保存する（同値変形） -/
theorem pivot_satisfies_iff {tab : Tableau} (hwf : WellFormed tab) {r c : Nat}
    (hr : r < tab.constraints.size)
    (hpv : (tab.constraints.getD r #[]).getD c 0 ≠ 0) (v : Nat → Rat) :
    SatisfiesTableau (pivot tab r c) v ↔ SatisfiesTableau tab v := by
  have hrsize : (tab.constraints.getD r #[]).size = tab.numVars + 1 := hwf.row_size r hr
  constructor
  · intro hsat i hi
    have hsat_r := hsat r (by rw [pivot_constraints_size]; exact hr)
    rw [pivot_numVars, pivot_row_eq hr] at hsat_r
    simp only [↓reduceIte] at hsat_r
    rw [dot_scaleRow _ _ _ _ (by omega), scaleRow_getD _ _ tab.numVars (by omega)] at hsat_r
    have hrow_r : dot (tab.constraints.getD r #[]) v tab.numVars =
        (tab.constraints.getD r #[]).getD tab.numVars 0 := by
      have hmul := congrArg (· * (tab.constraints.getD r #[]).getD c 0) hsat_r
      rw [rat_div_mul_cancel hpv, rat_div_mul_cancel hpv] at hmul
      exact hmul
    by_cases hir : i = r
    · subst hir; exact hrow_r
    · have hsat_i := hsat i (by rw [pivot_constraints_size]; exact hi)
      have hisize : (tab.constraints.getD i #[]).size = tab.numVars + 1 := hwf.row_size i hi
      rw [pivot_numVars, pivot_row_eq hi] at hsat_i
      simp only [hir, ↓reduceIte] at hsat_i
      rw [dot_subScaledRow _ _ _ _ _ (by omega), dot_scaleRow _ _ _ _ (by omega)] at hsat_i
      rw [subScaledRow_getD _ _ _ tab.numVars (by omega), scaleRow_getD _ _ tab.numVars (by omega)] at hsat_i
      rw [hrow_r] at hsat_i
      grind
  · intro hsat i hi
    rw [pivot_constraints_size] at hi
    have hisize : (tab.constraints.getD i #[]).size = tab.numVars + 1 := hwf.row_size i hi
    rw [pivot_numVars, pivot_row_eq hi]
    by_cases hir : i = r
    · subst hir
      simp only [↓reduceIte]
      rw [dot_scaleRow _ _ _ _ (by omega), scaleRow_getD _ _ tab.numVars (by omega), hsat i hi]
    · simp only [hir, ↓reduceIte]
      rw [dot_subScaledRow _ _ _ _ _ (by omega), dot_scaleRow _ _ _ _ (by omega)]
      rw [subScaledRow_getD _ _ _ tab.numVars (by omega), scaleRow_getD _ _ tab.numVars (by omega)]
      rw [hsat i hi, hsat r hr]

/-- ピボットは実行可能解の目的関数値を完全に保存する -/
theorem pivot_obj_invariant {tab : Tableau} (hwf : WellFormed tab) {r c : Nat}
    (hr : r < tab.constraints.size) {v : Nat → Rat} (hsat : SatisfiesTableau tab v) :
    tableauObjVal (pivot tab r c) v = tableauObjVal tab v := by
  have hrsize : (tab.constraints.getD r #[]).size = tab.numVars + 1 := hwf.row_size r hr
  have hosize : tab.objRow.size = tab.numVars + 1 := hwf.obj_size
  unfold tableauObjVal
  rw [pivot_numVars]
  change (subScaledRow tab.objRow
      (scaleRow (tab.constraints.getD r #[]) ((tab.constraints.getD r #[]).getD c 0))
      (tab.objRow.getD c 0)).getD tab.numVars 0 -
    dot (subScaledRow tab.objRow
      (scaleRow (tab.constraints.getD r #[]) ((tab.constraints.getD r #[]).getD c 0))
      (tab.objRow.getD c 0)) v tab.numVars =
    tab.objRow.getD tab.numVars 0 - dot tab.objRow v tab.numVars
  rw [subScaledRow_getD _ _ _ tab.numVars (by omega), scaleRow_getD _ _ tab.numVars (by omega)]
  rw [dot_subScaledRow _ _ _ _ _ (by omega), dot_scaleRow _ _ _ _ (by omega)]
  rw [hsat r hr]
  grind

/-- 最小比テストで選んだピボットは右辺非負 (`PrimalFeasible`) を保存する -/
theorem pivot_primalFeasible_of_leaving {tab : Tableau} (hwf : WellFormed tab)
    (hpf : PrimalFeasible tab) {r c : Nat} (hleav : findLeavingRow tab c = some r) :
    PrimalFeasible (pivot tab r c) := by
  have ⟨hr, hpos, hmin⟩ := findLeavingRow_some hleav
  intro i hi
  rw [pivot_constraints_size] at hi
  rw [pivot_numVars, pivot_entry_eq hwf hr hi (Nat.lt_succ_self tab.numVars)]
  by_cases hir : i = r
  · simp only [hir, ↓reduceIte]
    exact rat_div_nonneg (hpf r hr) hpos
  · simp only [hir, ↓reduceIte]
    have hbr : 0 ≤ (tab.constraints.getD r #[]).getD tab.numVars 0 /
        (tab.constraints.getD r #[]).getD c 0 := rat_div_nonneg (hpf r hr) hpos
    by_cases hai : 0 < (tab.constraints.getD i #[]).getD c 0
    · have hratio := hmin i hi hai
      have hmul := rat_le_of_div_le hai hratio
      rw [Rat.mul_comm] at hmul
      exact rat_sub_nonneg.mpr hmul
    · have hle0 : (tab.constraints.getD i #[]).getD c 0 ≤ 0 := rat_le_of_not_lt hai
      have hneg : 0 ≤ -((tab.constraints.getD i #[]).getD c 0) := rat_neg_nonneg hle0
      have hprod : 0 ≤ (-((tab.constraints.getD i #[]).getD c 0)) *
          ((tab.constraints.getD r #[]).getD tab.numVars 0 /
            (tab.constraints.getD r #[]).getD c 0) := Rat.mul_nonneg hneg hbr
      have hsum := rat_add_nonneg (hpf i hi) hprod
      have heq : (tab.constraints.getD i #[]).getD tab.numVars 0 +
          -((tab.constraints.getD i #[]).getD c 0) *
            ((tab.constraints.getD r #[]).getD tab.numVars 0 /
              (tab.constraints.getD r #[]).getD c 0) =
          (tab.constraints.getD i #[]).getD tab.numVars 0 -
            (tab.constraints.getD i #[]).getD c 0 *
              ((tab.constraints.getD r #[]).getD tab.numVars 0 /
                (tab.constraints.getD r #[]).getD c 0) := by grind
      rw [← heq]
      exact hsum

/-- 右辺が 0 の行に対するピボットも右辺非負 (`PrimalFeasible`) を保存する（Phase 1→2 移行用） -/
theorem pivot_primalFeasible_of_rhs_zero {tab : Tableau} (hwf : WellFormed tab)
    (hpf : PrimalFeasible tab) {r c : Nat} (hr : r < tab.constraints.size)
    (hrhs : (tab.constraints.getD r #[]).getD tab.numVars 0 = 0) :
    PrimalFeasible (pivot tab r c) := by
  intro i hi
  rw [pivot_constraints_size] at hi
  rw [pivot_numVars, pivot_entry_eq hwf hr hi (Nat.lt_succ_self tab.numVars)]
  simp only [hrhs, rat_zero_div, Rat.mul_zero]
  by_cases hir : i = r
  · simp only [hir, ↓reduceIte]
    exact Rat.le_refl
  · simp only [hir, ↓reduceIte]
    have hsub : (tab.constraints.getD i #[]).getD tab.numVars 0 - 0 =
        (tab.constraints.getD i #[]).getD tab.numVars 0 := by grind
    rw [hsub]
    exact hpf i hi

/-! ## 7. タブロー最適性・非有界性および `simplexLoop` の健全性 -/

/-- タブロー停止条件 (`findEnteringCol = none`) のもとでの最適性定理 -/
theorem tableau_optimal {tab : Tableau} (hv : ValidTableau tab)
    (hopt : findEnteringCol tab = none) :
    (∀ j, 0 ≤ basicSolution tab j) ∧
    SatisfiesTableau tab (basicSolution tab) ∧
    tableauObjVal tab (basicSolution tab) = tab.objRow.getD tab.numVars 0 ∧
    (∀ v : Nat → Rat, (∀ j < tab.numVars, 0 ≤ v j) → SatisfiesTableau tab v →
      tableauObjVal tab v ≤ tab.objRow.getD tab.numVars 0) := by
  refine ⟨basicSolution_nonneg hv, basicSolution_satisfies hv, basicSolution_objVal hv, ?_⟩
  intro v hv_nonneg _
  unfold tableauObjVal
  have hobj_nonneg : ∀ j < tab.numVars, 0 ≤ tab.objRow.getD j 0 := findEnteringCol_none hopt
  have hdot : 0 ≤ dot tab.objRow v tab.numVars := dot_nonneg hobj_nonneg hv_nonneg
  have hsub : 0 ≤ tab.objRow.getD tab.numVars 0 -
      (tab.objRow.getD tab.numVars 0 - dot tab.objRow v tab.numVars) := by
    have heq : tab.objRow.getD tab.numVars 0 -
        (tab.objRow.getD tab.numVars 0 - dot tab.objRow v tab.numVars) =
        dot tab.objRow v tab.numVars := by grind
    rw [heq]; exact hdot
  exact rat_sub_nonneg.mp hsub

/-- 非有界性を証明するための半直線方向ベクトル（基底部分） -/
private def lookupRayAux (tab : Tableau) (col j i remaining : Nat) : Rat :=
  match remaining with
  | 0 => 0
  | rem + 1 =>
    if tab.basis.getD i 0 == j then
      -((tab.constraints.getD i #[]).getD col 0)
    else
      lookupRayAux tab col j (i + 1) rem

private def rayBasisPart (tab : Tableau) (col j : Nat) : Rat :=
  lookupRayAux tab col j 0 tab.basis.size

private def rayDir (tab : Tableau) (col j : Nat) : Rat :=
  (if j = col then 1 else 0) + rayBasisPart tab col j

private theorem lookupRayAux_at_basis {tab : Tableau} (hc : CanonicalBasis tab)
    {col r start rem : Nat} (hsum : start + rem = tab.constraints.size)
    (hr1 : start ≤ r) (hr2 : r < tab.constraints.size) :
    lookupRayAux tab col (tab.basis.getD r 0) start rem =
      -((tab.constraints.getD r #[]).getD col 0) := by
  induction rem generalizing start with
  | zero => omega
  | succ m ih =>
    simp only [lookupRayAux]
    by_cases heq : tab.basis.getD start 0 == tab.basis.getD r 0
    · simp only [heq, ↓reduceIte]
      have hsr : start = r := basis_nodup hc (by omega) hr2 (eq_of_beq heq)
      subst hsr; rfl
    · simp only [heq]
      have hne : start ≠ r := by intro h; subst h; exact heq (by simp)
      exact ih (start := start + 1) (by omega) (by omega)

private theorem lookupRayAux_eq_zero {tab : Tableau} {col j start rem : Nat}
    (hnot : ∀ i, start ≤ i → i < start + rem → tab.basis.getD i 0 ≠ j) :
    lookupRayAux tab col j start rem = 0 := by
  induction rem generalizing start with
  | zero => rfl
  | succ m ih =>
    simp only [lookupRayAux]
    have hne : tab.basis.getD start 0 ≠ j := hnot start (Nat.le_refl _) (by omega)
    have hbeq : (tab.basis.getD start 0 == j) = false := beq_false_of_ne hne
    simp only [hbeq]
    exact ih (start := start + 1) (fun i h1 h2 => hnot i (by omega) (by omega))

private theorem rayBasisPart_at_basis {tab : Tableau} (hwf : WellFormed tab) (hc : CanonicalBasis tab)
    {col r : Nat} (hr : r < tab.constraints.size) :
    rayBasisPart tab col (tab.basis.getD r 0) = -((tab.constraints.getD r #[]).getD col 0) := by
  unfold rayBasisPart
  rw [hwf.basis_size]
  exact lookupRayAux_at_basis hc (by omega) (Nat.zero_le r) hr

private theorem rayBasisPart_nonbasic {tab : Tableau} (hwf : WellFormed tab) {col j : Nat}
    (hnot : ∀ i < tab.constraints.size, tab.basis.getD i 0 ≠ j) :
    rayBasisPart tab col j = 0 := by
  unfold rayBasisPart
  rw [hwf.basis_size]
  exact lookupRayAux_eq_zero (fun i _ hi => hnot i (by omega))

/-- 非有界条件 (`findEnteringCol = some col`, `findLeavingRow = none`) のもとでの非有界性定理 -/
theorem tableau_unbounded {tab : Tableau} (hv : ValidTableau tab) {col : Nat}
    (hent : findEnteringCol tab = some col)
    (hleav : findLeavingRow tab col = none) :
    ∀ M : Rat, ∃ v : Nat → Rat,
      (∀ j < tab.numVars, 0 ≤ v j) ∧
      SatisfiesTableau tab v ∧
      M < tableauObjVal tab v := by
  have ⟨hcol_lt, hobj_neg⟩ := findEnteringCol_some hent
  have hall_nonpos : ∀ i < tab.constraints.size, (tab.constraints.getD i #[]).getD col 0 ≤ 0 :=
    findLeavingRow_none hleav
  have hcol_nonbasic : ∀ i < tab.constraints.size, tab.basis.getD i 0 ≠ col := by
    intro i hi heq
    have h0 := hv.canon.obj_zero i hi
    rw [heq] at h0
    rw [h0] at hobj_neg
    exact rat_lt_irrefl hobj_neg
  have hray_nonneg : ∀ j, 0 ≤ rayDir tab col j := by
    intro j
    unfold rayDir
    have h1 : 0 ≤ (if j = col then (1 : Rat) else 0) := by
      by_cases h : j = col
      · simp only [h, ↓reduceIte]; exact by decide
      · simp only [h, ↓reduceIte]; exact Rat.le_refl
    have h2 : 0 ≤ rayBasisPart tab col j := by
      by_cases h : ∃ i < tab.constraints.size, tab.basis.getD i 0 = j
      · rcases h with ⟨i, hi, heq⟩
        rw [← heq, rayBasisPart_at_basis hv.wf hv.canon hi]
        exact rat_neg_nonneg (hall_nonpos i hi)
      · have hnot : ∀ i < tab.constraints.size, tab.basis.getD i 0 ≠ j := fun i hi heq => h ⟨i, hi, heq⟩
        rw [rayBasisPart_nonbasic hv.wf hnot]
        exact Rat.le_refl
    exact rat_add_nonneg h1 h2
  have hray_null : ∀ i < tab.constraints.size,
      dot (tab.constraints.getD i #[]) (rayDir tab col) tab.numVars = 0 := by
    intro i hi
    unfold rayDir
    rw [dot_add_vec]
    have hpart1 : dot (tab.constraints.getD i #[]) (fun j => if j = col then 1 else 0) tab.numVars =
        (tab.constraints.getD i #[]).getD col 0 := by
      rw [dot_single hcol_lt]
      · simp only [↓reduceIte, Rat.mul_one]
      · intro j _ hne; simp only [hne, ↓reduceIte, Rat.mul_zero]
    have hbi : tab.basis.getD i 0 < tab.numVars := by
      apply hv.wf.basis_lt i; rw [hv.wf.basis_size]; exact hi
    have hpart2 : dot (tab.constraints.getD i #[]) (rayBasisPart tab col) tab.numVars =
        -((tab.constraints.getD i #[]).getD col 0) := by
      rw [dot_single hbi]
      · rw [hv.canon.unit_col i hi i hi]
        simp only [↓reduceIte, Rat.one_mul]
        exact rayBasisPart_at_basis hv.wf hv.canon hi
      · intro j _ hne
        by_cases h : ∃ k < tab.constraints.size, tab.basis.getD k 0 = j
        · rcases h with ⟨k, hk, heq⟩
          have hki : k ≠ i := fun h' => hne (by subst h'; exact heq.symm)
          rw [← heq, hv.canon.unit_col k hk i hi]
          simp [Ne.symm hki]
        · have hnot : ∀ k < tab.constraints.size, tab.basis.getD k 0 ≠ j := fun k hk heq => h ⟨k, hk, heq⟩
          rw [rayBasisPart_nonbasic hv.wf hnot, Rat.mul_zero]
    rw [hpart1, hpart2]
    grind
  have hray_obj : dot tab.objRow (rayDir tab col) tab.numVars = tab.objRow.getD col 0 := by
    unfold rayDir
    rw [dot_add_vec]
    have hpart1 : dot tab.objRow (fun j => if j = col then 1 else 0) tab.numVars =
        tab.objRow.getD col 0 := by
      rw [dot_single hcol_lt]
      · simp only [↓reduceIte, Rat.mul_one]
      · intro j _ hne; simp only [hne, ↓reduceIte, Rat.mul_zero]
    have hpart2 : dot tab.objRow (rayBasisPart tab col) tab.numVars = 0 := by
      apply dot_eq_zero
      intro j _
      by_cases h : ∃ k < tab.constraints.size, tab.basis.getD k 0 = j
      · rcases h with ⟨k, hk, heq⟩
        rw [← heq, hv.canon.obj_zero k hk, Rat.zero_mul]
      · have hnot : ∀ k < tab.constraints.size, tab.basis.getD k 0 ≠ j := fun k hk heq => h ⟨k, hk, heq⟩
        rw [rayBasisPart_nonbasic hv.wf hnot, Rat.mul_zero]
    rw [hpart1, hpart2, Rat.add_zero]
  intro M
  let z0 := tab.objRow.getD tab.numVars 0
  let rc := -(tab.objRow.getD col 0)
  have hrc_pos : 0 < rc := rat_neg_pos hobj_neg
  let t : Rat := (if M < z0 then 0 else (M - z0) / rc) + 1
  have ht_nonneg : 0 ≤ t := by
    have hbase : 0 ≤ (if M < z0 then (0 : Rat) else (M - z0) / rc) := by
      by_cases hMz : M < z0
      · simp only [hMz, ↓reduceIte]; exact Rat.le_refl
      · simp only [hMz, ↓reduceIte]
        have hle : z0 ≤ M := rat_le_of_not_lt hMz
        exact rat_div_nonneg (rat_sub_nonneg.mpr hle) hrc_pos
    exact rat_add_nonneg hbase (by decide)
  refine ⟨fun j => basicSolution tab j + t * rayDir tab col j, ?_, ?_, ?_⟩
  · intro j _
    exact rat_add_nonneg (basicSolution_nonneg hv j) (Rat.mul_nonneg ht_nonneg (hray_nonneg j))
  · intro i hi
    rw [dot_add_vec, dot_scale_vec, basicSolution_satisfies hv i hi, hray_null i hi, Rat.mul_zero, Rat.add_zero]
  · unfold tableauObjVal
    rw [dot_add_vec, dot_scale_vec, hray_obj]
    have hdot0 : dot tab.objRow (basicSolution tab) tab.numVars = 0 := by
      have hbv := basicSolution_objVal hv
      unfold tableauObjVal at hbv
      grind
    rw [hdot0, Rat.zero_add]
    have hval_eq : z0 - t * tab.objRow.getD col 0 = z0 + t * rc := by
      dsimp only [rc]; grind
    change M < z0 - t * tab.objRow.getD col 0
    rw [hval_eq]
    by_cases hMz : M < z0
    · have ht1 : t = 1 := by simp only [t, hMz, ↓reduceIte, Rat.zero_add]
      rw [ht1, Rat.one_mul]
      have hz_lt : z0 < z0 + rc := by
        have := rat_add_lt_add_left (c := z0) hrc_pos
        rw [Rat.add_zero] at this
        exact this
      exact rat_lt_trans hMz hz_lt
    · have ht2 : t = (M - z0) / rc + 1 := by simp only [t, hMz, ↓reduceIte]
      rw [ht2, Rat.add_mul, Rat.one_mul, rat_div_mul_cancel (rat_ne_of_gt hrc_pos)]
      have hsimp : z0 + ((M - z0) + rc) = M + rc := by grind
      rw [hsimp]
      have := rat_add_lt_add_left (c := M) hrc_pos
      rw [Rat.add_zero] at this
      exact this

/-- `simplexLoop` が `.optimal optTab` を返したときの健全性 -/
theorem simplexLoop_optimal {tab optTab : Tableau} {maxIter : Nat}
    (hv : ValidTableau tab)
    (hloop : simplexLoop tab maxIter = .optimal optTab) :
    ValidTableau optTab ∧
    optTab.numVars = tab.numVars ∧
    findEnteringCol optTab = none ∧
    (∀ v, SatisfiesTableau optTab v ↔ SatisfiesTableau tab v) ∧
    (∀ v, SatisfiesTableau tab v → tableauObjVal optTab v = tableauObjVal tab v) := by
  induction maxIter generalizing tab with
  | zero =>
    unfold simplexLoop at hloop
    cases hent : findEnteringCol tab with
    | none =>
      rw [hent] at hloop
      injection hloop with heq
      subst heq
      exact ⟨hv, rfl, hent, fun _ => Iff.rfl, fun _ _ => rfl⟩
    | some col =>
      rw [hent] at hloop
      contradiction
  | succ fuel ih =>
    unfold simplexLoop at hloop
    cases hent : findEnteringCol tab with
    | none =>
      rw [hent] at hloop
      injection hloop with heq
      subst heq
      exact ⟨hv, rfl, hent, fun _ => Iff.rfl, fun _ _ => rfl⟩
    | some col =>
      rw [hent] at hloop
      dsimp only at hloop
      cases hleav : findLeavingRow tab col with
      | none =>
        rw [hleav] at hloop
        contradiction
      | some row =>
        rw [hleav] at hloop
        dsimp only at hloop
        have ⟨hcol_lt, _⟩ := findEnteringCol_some hent
        have ⟨hrow_lt, hpv_pos, _⟩ := findLeavingRow_some hleav
        have hpv_ne : (tab.constraints.getD row #[]).getD col 0 ≠ 0 := rat_ne_of_gt hpv_pos
        have hv_next : ValidTableau (pivot tab row col) :=
          ⟨pivot_wellFormed hv.wf hrow_lt hcol_lt,
           pivot_canonical hv.wf hv.canon hrow_lt hcol_lt hpv_ne,
           pivot_primalFeasible_of_leaving hv.wf hv.primal hleav⟩
        have ⟨hv_opt, hnv, hopt_end, hsat_iff, hobj_eq⟩ := ih hv_next hloop
        refine ⟨hv_opt, by rw [hnv, pivot_numVars], hopt_end, ?_, ?_⟩
        · intro v
          exact (hsat_iff v).trans (pivot_satisfies_iff hv.wf hrow_lt hpv_ne v)
        · intro v hsat
          have hsat' : SatisfiesTableau (pivot tab row col) v :=
            (pivot_satisfies_iff hv.wf hrow_lt hpv_ne v).mpr hsat
          rw [hobj_eq v hsat', pivot_obj_invariant hv.wf hrow_lt hsat]

/-- `simplexLoop` が `.unbounded` を返したときの健全性 -/
theorem simplexLoop_unbounded {tab : Tableau} {maxIter : Nat}
    (hv : ValidTableau tab)
    (hloop : simplexLoop tab maxIter = .unbounded) :
    ∀ M : Rat, ∃ v : Nat → Rat,
      (∀ j < tab.numVars, 0 ≤ v j) ∧
      SatisfiesTableau tab v ∧
      M < tableauObjVal tab v := by
  induction maxIter generalizing tab with
  | zero =>
    unfold simplexLoop at hloop
    cases hent : findEnteringCol tab with
    | none => rw [hent] at hloop; contradiction
    | some _ => rw [hent] at hloop; contradiction
  | succ fuel ih =>
    unfold simplexLoop at hloop
    cases hent : findEnteringCol tab with
    | none => rw [hent] at hloop; contradiction
    | some col =>
      rw [hent] at hloop
      dsimp only at hloop
      cases hleav : findLeavingRow tab col with
      | none =>
        exact tableau_unbounded hv hent hleav
      | some row =>
        rw [hleav] at hloop
        dsimp only at hloop
        have ⟨hcol_lt, _⟩ := findEnteringCol_some hent
        have ⟨hrow_lt, hpv_pos, _⟩ := findLeavingRow_some hleav
        have hpv_ne : (tab.constraints.getD row #[]).getD col 0 ≠ 0 := rat_ne_of_gt hpv_pos
        have hv_next : ValidTableau (pivot tab row col) :=
          ⟨pivot_wellFormed hv.wf hrow_lt hcol_lt,
           pivot_canonical hv.wf hv.canon hrow_lt hcol_lt hpv_ne,
           pivot_primalFeasible_of_leaving hv.wf hv.primal hleav⟩
        intro M
        have ⟨v, hv_nn, hsat', hgt'⟩ := ih hv_next hloop M
        have hsat : SatisfiesTableau tab v := (pivot_satisfies_iff hv.wf hrow_lt hpv_ne v).mp hsat'
        rw [pivot_obj_invariant hv.wf hrow_lt hsat] at hgt'
        exact ⟨v, by simpa [pivot_numVars] using hv_nn, hsat, hgt'⟩

/-! ## 8. `priceObj` および Phase 1 → Phase 2 移行 (`transitionToPhase2`) の健全性 -/

/-- `priceObjAux` のサイズ保存 -/
theorem priceObjAux_size (rows : Array (Array Rat)) (basis : Array Nat)
    (rawObj : Array Rat) (k : Nat) :
    (priceObjAux rows basis rawObj k).size = rawObj.size := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [priceObjAux, subScaledRow_size, ih]

/-- `priceObjAux` は処理済みの基底変数 `0 .. k-1` の係数を 0 にする -/
theorem priceObjAux_zero {rows : Array (Array Rat)} {basis : Array Nat} {rawObj : Array Rat}
    {numVars k : Nat}
    (hk : k ≤ rows.size)
    (hobj_size : rawObj.size = numVars + 1)
    (hbasis_lt : ∀ i < rows.size, basis.getD i 0 < numVars)
    (hunit : ∀ i < rows.size, ∀ r < rows.size,
      (rows.getD r #[]).getD (basis.getD i 0) 0 = if r = i then 1 else 0) :
    ∀ i < k, (priceObjAux rows basis rawObj k).getD (basis.getD i 0) 0 = 0 := by
  induction k with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    simp only [priceObjAux]
    have hbi : basis.getD i 0 < numVars := hbasis_lt i (by omega)
    have hacc_size : (priceObjAux rows basis rawObj m).size = numVars + 1 := by
      rw [priceObjAux_size, hobj_size]
    rw [subScaledRow_getD _ _ _ (basis.getD i 0) (by omega)]
    by_cases him : i = m
    · subst him
      rw [hunit i (by omega) i (by omega)]
      simp only [↓reduceIte]; grind
    · have him_lt : i < m := by omega
      rw [ih (by omega) i him_lt]
      rw [hunit i (by omega) m (by omega)]
      simp only [Ne.symm him, ↓reduceIte]; grind

/-- `priceObjAux` は全行方程式を満たす割り当て `v` に対して目的関数値を保存する -/
theorem priceObjAux_obj_invariant {rows : Array (Array Rat)} {basis : Array Nat}
    {rawObj : Array Rat} {numVars k : Nat} {v : Nat → Rat}
    (hk : k ≤ rows.size)
    (hobj_size : rawObj.size = numVars + 1)
    (hsat : ∀ i < rows.size, dot (rows.getD i #[]) v numVars = (rows.getD i #[]).getD numVars 0) :
    (priceObjAux rows basis rawObj k).getD numVars 0 -
      dot (priceObjAux rows basis rawObj k) v numVars =
    rawObj.getD numVars 0 - dot rawObj v numVars := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [priceObjAux]
    have hacc_size : (priceObjAux rows basis rawObj m).size = numVars + 1 := by
      rw [priceObjAux_size, hobj_size]
    rw [subScaledRow_getD _ _ _ numVars (by omega)]
    rw [dot_subScaledRow _ _ _ _ _ (by omega)]
    rw [hsat m (by omega)]
    have heq : (priceObjAux rows basis rawObj m).getD numVars 0 -
        (priceObjAux rows basis rawObj m).getD (basis.getD m 0) 0 * (rows.getD m #[]).getD numVars 0 -
        (dot (priceObjAux rows basis rawObj m) v numVars -
          (priceObjAux rows basis rawObj m).getD (basis.getD m 0) 0 *
            (rows.getD m #[]).getD numVars 0) =
        (priceObjAux rows basis rawObj m).getD numVars 0 -
          dot (priceObjAux rows basis rawObj m) v numVars := by grind
    rw [heq]
    exact ih (by omega)

/-- `findNonZeroColAux` の仕様補題 -/
theorem findNonZeroColAux_some {row : Array Rat} {start rem col : Nat}
    (h : findNonZeroColAux row start rem = some col) :
    start ≤ col ∧ col < start + rem ∧ row.getD col 0 ≠ 0 := by
  induction rem generalizing start with
  | zero => simp [findNonZeroColAux] at h
  | succ m ih =>
    simp only [findNonZeroColAux] at h
    by_cases hnz : (row.getD start 0 != 0) = true
    · simp only [hnz, ↓reduceIte] at h
      injection h with hcol; subst hcol
      have hne : row.getD start 0 ≠ 0 := by simpa using hnz
      exact ⟨Nat.le_refl _, by omega, hne⟩
    · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h
      have ⟨h1, h2, h3⟩ := ih h
      exact ⟨by omega, by omega, h3⟩

theorem findNonZeroColAux_none {row : Array Rat} {start rem : Nat}
    (h : findNonZeroColAux row start rem = none) :
    ∀ j, start ≤ j → j < start + rem → row.getD j 0 = 0 := by
  induction rem generalizing start with
  | zero => intro j h1 h2; omega
  | succ m ih =>
    simp only [findNonZeroColAux] at h
    by_cases hnz : (row.getD start 0 != 0) = true
    · simp only [hnz, ↓reduceIte] at h; contradiction
    · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h
      have h0 : row.getD start 0 = 0 := by simpa using hnz
      intro j h1 h2
      by_cases hjs : j = start
      · subst hjs; exact h0
      · exact ih h j (by omega) (by omega)

/-- `findArtBasisRowAux` の仕様補題 -/
theorem findArtBasisRowAux_some {basis : Array Nat} {numRealVars start rem idx : Nat}
    (h : findArtBasisRowAux basis numRealVars start rem = some idx) :
    start ≤ idx ∧ idx < start + rem ∧ numRealVars ≤ basis.getD idx 0 := by
  induction rem generalizing start with
  | zero => simp [findArtBasisRowAux] at h
  | succ m ih =>
    simp only [findArtBasisRowAux] at h
    by_cases hge : basis.getD start 0 ≥ numRealVars
    · simp only [hge, ↓reduceIte] at h
      injection h with hidx; subst hidx
      exact ⟨Nat.le_refl _, by omega, hge⟩
    · simp only [hge, ↓reduceIte] at h
      have ⟨h1, h2, h3⟩ := ih h
      exact ⟨by omega, by omega, h3⟩

theorem findArtBasisRowAux_none {basis : Array Nat} {numRealVars start rem : Nat}
    (h : findArtBasisRowAux basis numRealVars start rem = none) :
    ∀ i, start ≤ i → i < start + rem → basis.getD i 0 < numRealVars := by
  induction rem generalizing start with
  | zero => intro i h1 h2; omega
  | succ m ih =>
    simp only [findArtBasisRowAux] at h
    by_cases hge : basis.getD start 0 ≥ numRealVars
    · simp only [hge, ↓reduceIte] at h; contradiction
    · simp only [hge, ↓reduceIte] at h
      intro i h1 h2
      by_cases his : i = start
      · subst his; omega
      · exact ih h i (by omega) (by omega)

/-- 基底に含まれる人為変数（インデックス `≥ numRealVars`）の個数 -/
def countArtInBasisAux (basis : Array Nat) (numRealVars : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => countArtInBasisAux basis numRealVars k + (if basis.getD k 0 ≥ numRealVars then 1 else 0)

def countArtInBasis (basis : Array Nat) (numRealVars : Nat) : Nat :=
  countArtInBasisAux basis numRealVars basis.size

theorem countArtInBasisAux_le (basis : Array Nat) (numRealVars k : Nat) :
    countArtInBasisAux basis numRealVars k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [countArtInBasisAux]
    by_cases h : basis.getD m 0 ≥ numRealVars
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega

theorem countArtInBasis_le_size (basis : Array Nat) (numRealVars : Nat) :
    countArtInBasis basis numRealVars ≤ basis.size :=
  countArtInBasisAux_le basis numRealVars basis.size

/-- `pivot` により基底から人為変数 1 つを実変数に入れ替えると、基底内の人為変数個数が 1 減る -/
theorem countArtInBasis_pivot_lt {tab : Tableau} {numRealVars r c : Nat}
    (hr : r < tab.basis.size)
    (hart : numRealVars ≤ tab.basis.getD r 0)
    (hreal : c < numRealVars) :
    countArtInBasis (pivot tab r c).basis numRealVars + 1 =
      countArtInBasis tab.basis numRealVars := by
  unfold countArtInBasis
  rw [pivot_basis_size]
  suffices ∀ k ≤ tab.basis.size,
      countArtInBasisAux (pivot tab r c).basis numRealVars k + (if r < k then 1 else 0) =
      countArtInBasisAux tab.basis numRealVars k by
    have h := this tab.basis.size (Nat.le_refl _)
    simp only [hr, ↓reduceIte] at h
    exact h
  intro k hk
  induction k with
  | zero => simp [countArtInBasisAux]
  | succ m ih =>
    simp only [countArtInBasisAux]
    rw [pivot_basis_eq (by omega)]
    have ihm := ih (by omega)
    by_cases hrm : r = m
    · subst hrm
      have h1 : ¬ (r < r) := Nat.lt_irrefl r
      have h2 : r < r + 1 := Nat.lt_succ_self r
      have h3 : ¬ (c ≥ numRealVars) := by omega
      simp only [h1, h2, h3, hart, ↓reduceIte] at ihm ⊢
      omega
    · have hne : m ≠ r := Ne.symm hrm
      simp only [hne, ↓reduceIte]
      have hiff : (r < m + 1) ↔ (r < m) := by omega
      by_cases hlt : r < m
      · have hlt' : r < m + 1 := hiff.mpr hlt
        simp only [hlt, hlt', ↓reduceIte] at ihm ⊢
        omega
      · have hlt' : ¬ (r < m + 1) := fun h => hlt (hiff.mp h)
        simp only [hlt, hlt', ↓reduceIte] at ihm ⊢
        omega

/-- `dropRow` の基本性質 -/
theorem dropRow_constraints_size (tab : Tableau) (idx : Nat) :
    (dropRow tab idx).constraints.size = tab.constraints.size - 1 := by
  simp [dropRow]

theorem dropRow_basis_size (tab : Tableau) (idx : Nat) :
    (dropRow tab idx).basis.size = tab.basis.size - 1 := by
  simp [dropRow]

theorem dropRow_row_eq {tab : Tableau} {idx i : Nat} (hi : i < tab.constraints.size - 1) :
    (dropRow tab idx).constraints.getD i #[] =
      tab.constraints.getD (if i < idx then i else i + 1) #[] := by
  unfold dropRow; dsimp only
  rw [getD_ofFn _ i #[] hi]

theorem dropRow_basis_eq {tab : Tableau} {idx i : Nat} (hi : i < tab.basis.size - 1) :
    (dropRow tab idx).basis.getD i 0 =
      tab.basis.getD (if i < idx then i else i + 1) 0 := by
  unfold dropRow; dsimp only
  rw [getD_ofFn _ i 0 hi]

/-- `dropRow` により人為変数が基底にある行を削除すると、基底内の人為変数個数が 1 減る -/
theorem countArtInBasis_dropRow_lt {tab : Tableau} {numRealVars idx : Nat}
    (hidx : idx < tab.basis.size)
    (hart : numRealVars ≤ tab.basis.getD idx 0) :
    countArtInBasis (dropRow tab idx).basis numRealVars + 1 =
      countArtInBasis tab.basis numRealVars := by
  unfold countArtInBasis
  rw [dropRow_basis_size]
  suffices ∀ k ≤ tab.basis.size - 1,
      countArtInBasisAux (dropRow tab idx).basis numRealVars k + (if idx ≤ k then 1 else 0) =
      countArtInBasisAux tab.basis numRealVars (if idx ≤ k then k + 1 else k) by
    have h := this (tab.basis.size - 1) (Nat.le_refl _)
    have hle : idx ≤ tab.basis.size - 1 := by omega
    have hsz : tab.basis.size - 1 + 1 = tab.basis.size := by omega
    simp only [hle, ↓reduceIte, hsz] at h
    exact h
  intro k hk
  induction k with
  | zero =>
    by_cases h0 : idx = 0
    · subst h0
      simp only [countArtInBasisAux, Nat.le_refl, ↓reduceIte, hart]
    · have hnot : ¬ (idx ≤ 0) := by omega
      simp only [countArtInBasisAux, hnot, ↓reduceIte]
  | succ m ih =>
    have ihm := ih (by omega)
    by_cases hlt : m < idx
    · have h1 : ¬ (idx ≤ m) := by omega
      simp only [h1, ↓reduceIte] at ihm
      by_cases heq : idx = m + 1
      · have h2 : idx ≤ m + 1 := by omega
        have hm1 : (if idx ≤ m + 1 then m + 1 + 1 else m + 1) = (m + 1) + 1 := by
          simp only [h2, ↓reduceIte]
        rw [hm1]
        simp only [h2, ↓reduceIte]
        simp only [countArtInBasisAux]
        rw [dropRow_basis_eq (by omega)]
        have hart' : tab.basis.getD (m + 1) 0 ≥ numRealVars := by rw [← heq]; exact hart
        simp only [hlt, ↓reduceIte, hart']
        omega
      · have h2 : ¬ (idx ≤ m + 1) := by omega
        have hm1 : (if idx ≤ m + 1 then m + 1 + 1 else m + 1) = m + 1 := by
          simp only [h2, ↓reduceIte]
        rw [hm1]
        simp only [h2, ↓reduceIte]
        simp only [countArtInBasisAux]
        rw [dropRow_basis_eq (by omega)]
        simp only [hlt, ↓reduceIte]
        omega
    · have h1 : idx ≤ m := by omega
      have h2 : idx ≤ m + 1 := by omega
      have hite1 : (if idx ≤ m then 1 else 0) = 1 := by simp [h1]
      have hite2 : (if idx ≤ m then m + 1 else m) = m + 1 := by simp [h1]
      have hite3 : (if idx ≤ m + 1 then 1 else 0) = 1 := by simp [h2]
      have hite4 : (if idx ≤ m + 1 then m + 1 + 1 else m + 1) = (m + 1) + 1 := by simp [h2]
      rw [hite1, hite2] at ihm
      rw [hite3, hite4]
      simp only [countArtInBasisAux] at ihm ⊢
      rw [dropRow_basis_eq (by omega)]
      simp only [hlt, ↓reduceIte]
      omega

theorem dropRow_valid {tab : Tableau} (hv : ValidTableau tab) {idx : Nat}
    (hidx : idx < tab.constraints.size) :
    ValidTableau (dropRow tab idx) := by
  have hwf : WellFormed (dropRow tab idx) := {
    basis_size := by rw [dropRow_basis_size, dropRow_constraints_size, hv.wf.basis_size]
    obj_size := hv.wf.obj_size
    row_size := by
      intro i hi
      rw [dropRow_constraints_size] at hi
      rw [dropRow_row_eq hi]
      exact hv.wf.row_size _ (by split <;> omega)
    basis_lt := by
      intro i hi
      rw [dropRow_basis_size] at hi
      rw [dropRow_basis_eq hi]
      exact hv.wf.basis_lt _ (by split <;> omega)
  }
  have hcan : CanonicalBasis (dropRow tab idx) := {
    unit_col := by
      intro i hi k hk
      rw [dropRow_constraints_size] at hi hk
      have hib : i < tab.basis.size - 1 := by rw [hv.wf.basis_size]; exact hi
      rw [dropRow_row_eq hk, dropRow_basis_eq hib]
      rw [hv.canon.unit_col _ (by split <;> omega) _ (by split <;> omega)]
      by_cases hik : k = i
      · subst hik; simp
      · have hsrc_ne : (if k < idx then k else k + 1) ≠ (if i < idx then i else i + 1) := by
          split <;> split <;> omega
        simp [hik, hsrc_ne]
    obj_zero := by
      intro i hi
      rw [dropRow_constraints_size] at hi
      have hib : i < tab.basis.size - 1 := by rw [hv.wf.basis_size]; exact hi
      rw [dropRow_basis_eq hib]
      exact hv.canon.obj_zero _ (by split <;> omega)
  }
  have hpf : PrimalFeasible (dropRow tab idx) := by
    intro i hi
    rw [dropRow_constraints_size] at hi
    rw [dropRow_row_eq hi]
    exact hv.primal _ (by split <;> omega)
  exact ⟨hwf, hcan, hpf⟩

/-- 実変数列と右辺がすべて 0 の行を削除しても、人為変数 0 の割り当てに対する制約充足は同値 -/
theorem dropRow_satisfies_iff {tab : Tableau} {numRealVars idx : Nat}
    (hidx : idx < tab.constraints.size)
    (hreal_le : numRealVars ≤ tab.numVars)
    (hrow_zero : ∀ j < numRealVars, (tab.constraints.getD idx #[]).getD j 0 = 0)
    (hrhs_zero : (tab.constraints.getD idx #[]).getD tab.numVars 0 = 0)
    {v : Nat → Rat} (hv_art : ∀ j, numRealVars ≤ j → j < tab.numVars → v j = 0) :
    SatisfiesTableau (dropRow tab idx) v ↔ SatisfiesTableau tab v := by
  constructor
  · intro hsat i hi
    by_cases hix : i = idx
    · subst hix
      rw [hrhs_zero, dot_eq_of_zero_above hreal_le hv_art]
      exact dot_eq_zero (fun j hj => by rw [hrow_zero j hj, Rat.zero_mul])
    · by_cases hlt : i < idx
      · have hi' : i < (dropRow tab idx).constraints.size := by rw [dropRow_constraints_size]; omega
        have h := hsat i hi'
        rw [dropRow_row_eq (by omega)] at h
        simp only [hlt, ↓reduceIte] at h
        exact h
      · have hi' : i - 1 < (dropRow tab idx).constraints.size := by rw [dropRow_constraints_size]; omega
        have h := hsat (i - 1) hi'
        rw [dropRow_row_eq (by omega)] at h
        have hnotlt : ¬ (i - 1 < idx) := by omega
        have hadd : i - 1 + 1 = i := by omega
        simp only [hnotlt, ↓reduceIte, hadd] at h
        exact h
  · intro hsat i hi
    rw [dropRow_constraints_size] at hi
    rw [dropRow_row_eq hi]
    exact hsat _ (by split <;> omega)

/-- `eliminateArtificials` の健全性: すべての人為変数を基底から除去し、制約を保存する -/
theorem eliminateArtificials_sound {tab : Tableau} {numRealVars fuel : Nat}
    (hv : ValidTableau tab)
    (hreal_le : numRealVars ≤ tab.numVars)
    (hfuel : countArtInBasis tab.basis numRealVars ≤ fuel)
    (hart_rhs_zero : ∀ i < tab.constraints.size, numRealVars ≤ tab.basis.getD i 0 →
      (tab.constraints.getD i #[]).getD tab.numVars 0 = 0) :
    let res := eliminateArtificials tab numRealVars fuel
    ValidTableau res ∧
    res.numVars = tab.numVars ∧
    (∀ i < res.basis.size, res.basis.getD i 0 < numRealVars) ∧
    (∀ v : Nat → Rat, (∀ j, numRealVars ≤ j → j < tab.numVars → v j = 0) →
      (SatisfiesTableau res v ↔ SatisfiesTableau tab v)) := by
  induction fuel generalizing tab with
  | zero =>
    dsimp only [eliminateArtificials]
    have hnone : ∀ i < tab.basis.size, tab.basis.getD i 0 < numRealVars := by
      have hcnt0 : countArtInBasis tab.basis numRealVars = 0 := by omega
      intro i hi
      by_cases hlt : tab.basis.getD i 0 < numRealVars
      · exact hlt
      · exfalso
        have hge : numRealVars ≤ tab.basis.getD i 0 := by omega
        have hpos : ∀ k, i < k → 0 < countArtInBasisAux tab.basis numRealVars k := by
          intro k hik
          induction k with
          | zero => omega
          | succ m ihm =>
            simp only [countArtInBasisAux]
            by_cases him : i = m
            · subst him; simp only [hge, ↓reduceIte]; omega
            · have := ihm (by omega); omega
        have := hpos tab.basis.size hi
        unfold countArtInBasis at hcnt0
        omega
    exact ⟨hv, rfl, hnone, fun _ _ => Iff.rfl⟩
  | succ f ih =>
    dsimp only [eliminateArtificials]
    cases hfind : findArtBasisRowAux tab.basis numRealVars 0 tab.basis.size with
    | none =>
      dsimp only
      have hall := findArtBasisRowAux_none hfind
      exact ⟨hv, rfl, fun i hi => hall i (Nat.zero_le i) (by omega), fun _ _ => Iff.rfl⟩
    | some idx =>
      dsimp only
      have ⟨_, hidx_lt_b, hidx_art⟩ := findArtBasisRowAux_some hfind
      have hidx_lt : idx < tab.constraints.size := by rw [← hv.wf.basis_size]; omega
      have hidx_rhs0 : (tab.constraints.getD idx #[]).getD tab.numVars 0 = 0 :=
        hart_rhs_zero idx hidx_lt hidx_art
      cases hnz : findNonZeroColAux (tab.constraints.getD idx #[]) 0 numRealVars with
      | some pCol =>
        dsimp only
        have ⟨_, hpCol_real, hpv_ne⟩ := findNonZeroColAux_some hnz
        have hpCol_lt : pCol < tab.numVars := by omega
        have hv_next : ValidTableau (pivot tab idx pCol) :=
          ⟨pivot_wellFormed hv.wf hidx_lt hpCol_lt,
           pivot_canonical hv.wf hv.canon hidx_lt hpCol_lt hpv_ne,
           pivot_primalFeasible_of_rhs_zero hv.wf hv.primal hidx_lt hidx_rhs0⟩
        have hcnt_dec := countArtInBasis_pivot_lt (r := idx) (c := pCol) (by omega) hidx_art (by omega)
        have hart_next : ∀ i < (pivot tab idx pCol).constraints.size,
            numRealVars ≤ (pivot tab idx pCol).basis.getD i 0 →
            ((pivot tab idx pCol).constraints.getD i #[]).getD (pivot tab idx pCol).numVars 0 = 0 := by
          intro i hi hbi_art
          rw [pivot_constraints_size] at hi
          have hib : i < tab.basis.size := by rw [hv.wf.basis_size]; exact hi
          rw [pivot_basis_eq hib] at hbi_art
          rw [pivot_numVars, pivot_entry_eq hv.wf hidx_lt hi (Nat.lt_succ_self tab.numVars)]
          by_cases hir : i = idx
          · subst hir
            simp only [↓reduceIte] at hbi_art
            omega
          · simp only [hir, ↓reduceIte] at hbi_art ⊢
            rw [hidx_rhs0, rat_zero_div, Rat.mul_zero, hart_rhs_zero i hi hbi_art]
            grind
        have ⟨hv_res, hnv, hreal_res, hsat_res⟩ :=
          ih hv_next (by rw [pivot_numVars]; exact hreal_le) (by omega) hart_next
        refine ⟨hv_res, by rw [hnv, pivot_numVars], hreal_res, ?_⟩
        intro v hv_art
        have h1 := hsat_res v (by simpa [pivot_numVars] using hv_art)
        exact h1.trans (pivot_satisfies_iff hv.wf hidx_lt hpv_ne v)
      | none =>
        dsimp only
        have hrow_zero : ∀ j < numRealVars, (tab.constraints.getD idx #[]).getD j 0 = 0 :=
          fun j hj => findNonZeroColAux_none hnz j (Nat.zero_le j) (by omega)
        have hv_next := dropRow_valid hv hidx_lt
        have hcnt_dec := countArtInBasis_dropRow_lt (idx := idx) (by omega) hidx_art
        have hart_next : ∀ i < (dropRow tab idx).constraints.size,
            numRealVars ≤ (dropRow tab idx).basis.getD i 0 →
            ((dropRow tab idx).constraints.getD i #[]).getD (dropRow tab idx).numVars 0 = 0 := by
          intro i hi hbi_art
          rw [dropRow_constraints_size] at hi
          have hib : i < tab.basis.size - 1 := by rw [hv.wf.basis_size]; exact hi
          rw [dropRow_basis_eq hib] at hbi_art
          rw [dropRow_row_eq hi]
          exact hart_rhs_zero _ (by split <;> omega) hbi_art
        have ⟨hv_res, hnv, hreal_res, hsat_res⟩ := ih hv_next hreal_le (by omega) hart_next
        refine ⟨hv_res, hnv, hreal_res, ?_⟩
        intro v hv_art
        exact (hsat_res v hv_art).trans (dropRow_satisfies_iff hidx_lt hreal_le hrow_zero hidx_rhs0 hv_art)

/-- 最適化方向の符号 (`maximize → 1`, `minimize → -1`) -/
def senseSign (s : ObjectiveSense) : Rat :=
  match s with
  | .maximize => 1
  | .minimize => -1

/-- 問題の元の目的関数値 `c · x` -/
def objVal (prob : LPProblem) (x : Nat → Rat) : Rat :=
  dot prob.objective x prob.objective.size

/-- `buildPhase2Tableau` の健全性 -/
theorem buildPhase2Tableau_sound {tab : Tableau} {prob : LPProblem} {numRealVars : Nat}
    (hv : ValidTableau tab)
    (hreal_le : numRealVars ≤ tab.numVars)
    (hobj_le : prob.objective.size ≤ numRealVars)
    (hbasis_real : ∀ i < tab.basis.size, tab.basis.getD i 0 < numRealVars) :
    let p2 := buildPhase2Tableau tab prob numRealVars
    ValidTableau p2 ∧
    p2.numVars = numRealVars ∧
    (∀ v : Nat → Rat, (∀ j, numRealVars ≤ j → j < tab.numVars → v j = 0) →
      (SatisfiesTableau p2 v ↔ SatisfiesTableau tab v)) ∧
    (∀ v : Nat → Rat, SatisfiesTableau p2 v →
      tableauObjVal p2 v = senseSign prob.sense * objVal prob v) := by
  let p2 := buildPhase2Tableau tab prob numRealVars
  have hp2_csize : p2.constraints.size = tab.constraints.size := by
    simp [p2, buildPhase2Tableau]
  have hp2_bsize : p2.basis.size = tab.basis.size := rfl
  have hp2_row : ∀ i (hi : i < tab.constraints.size) (j : Nat) (hj : j < numRealVars + 1),
      (p2.constraints.getD i #[]).getD j 0 =
        if j = numRealVars then (tab.constraints.getD i #[]).getD tab.numVars 0
        else (tab.constraints.getD i #[]).getD j 0 := by
    intro i hi j hj
    dsimp only [p2, buildPhase2Tableau]
    rw [getD_ofFn _ i #[] hi, getD_ofFn _ j 0 hj]
    simp only [beq_iff_eq]
    rw [getD_eq_getElem tab.constraints i #[] hi]
    rfl
  have hp2_row_size : ∀ i < p2.constraints.size, (p2.constraints.getD i #[]).size = numRealVars + 1 := by
    intro i hi
    rw [hp2_csize] at hi
    dsimp only [p2, buildPhase2Tableau]
    rw [getD_ofFn _ i #[] hi]
    simp
  have hunit_p2 : ∀ i < p2.constraints.size, ∀ k < p2.constraints.size,
      (p2.constraints.getD k #[]).getD (p2.basis.getD i 0) 0 = if k = i then 1 else 0 := by
    intro i hi k hk
    rw [hp2_csize] at hi hk
    have hbi : tab.basis.getD i 0 < numRealVars := hbasis_real i (by rw [hv.wf.basis_size]; exact hi)
    change (p2.constraints.getD k #[]).getD (tab.basis.getD i 0) 0 = if k = i then 1 else 0
    rw [hp2_row k hk (tab.basis.getD i 0) (by omega)]
    have hne : tab.basis.getD i 0 ≠ numRealVars := by omega
    simp only [hne, ↓reduceIte]
    exact hv.canon.unit_col i hi k hk
  have hwf_p2 : WellFormed p2 := {
    basis_size := by rw [hp2_bsize, hp2_csize, hv.wf.basis_size]
    obj_size := by simp [p2, buildPhase2Tableau, priceObj, priceObjAux_size]
    row_size := hp2_row_size
    basis_lt := fun i hi => hbasis_real i hi
  }
  have hcan_p2 : CanonicalBasis p2 := {
    unit_col := hunit_p2
    obj_zero := by
      intro i hi
      dsimp only [p2, buildPhase2Tableau, priceObj]
      exact priceObjAux_zero (numVars := numRealVars) (Nat.le_refl _) (by simp)
        (fun idx hidx => hbasis_real idx (by rw [hv.wf.basis_size]; simpa using hidx))
        (by simpa [p2, buildPhase2Tableau] using hunit_p2) i (by simpa [p2, buildPhase2Tableau] using hi)
  }
  have hpf_p2 : PrimalFeasible p2 := by
    intro i hi
    rw [hp2_csize] at hi
    change 0 ≤ (p2.constraints.getD i #[]).getD numRealVars 0
    rw [hp2_row i hi numRealVars (Nat.lt_succ_self numRealVars)]
    simp only [↓reduceIte]
    exact hv.primal i hi
  refine ⟨⟨hwf_p2, hcan_p2, hpf_p2⟩, rfl, ?_, ?_⟩
  · intro v hv_art
    constructor
    · intro hsat i hi
      have h := hsat i (by rw [hp2_csize]; exact hi)
      change dot (p2.constraints.getD i #[]) v numRealVars =
        (p2.constraints.getD i #[]).getD numRealVars 0 at h
      rw [hp2_row i hi numRealVars (Nat.lt_succ_self numRealVars)] at h
      simp only [↓reduceIte] at h
      rw [dot_eq_of_zero_above hreal_le hv_art]
      have hdot_eq : dot (p2.constraints.getD i #[]) v numRealVars =
          dot (tab.constraints.getD i #[]) v numRealVars := by
        apply dot_congr
        · intro j hj
          rw [hp2_row i hi j (by omega)]
          have hne : j ≠ numRealVars := by omega
          simp only [hne, ↓reduceIte]
        · intro _ _; rfl
      rw [← hdot_eq]; exact h
    · intro hsat i hi
      rw [hp2_csize] at hi
      change dot (p2.constraints.getD i #[]) v numRealVars =
        (p2.constraints.getD i #[]).getD numRealVars 0
      rw [hp2_row i hi numRealVars (Nat.lt_succ_self numRealVars)]
      simp only [↓reduceIte]
      have hdot_eq : dot (p2.constraints.getD i #[]) v numRealVars =
          dot (tab.constraints.getD i #[]) v numRealVars := by
        apply dot_congr
        · intro j hj
          rw [hp2_row i hi j (by omega)]
          have hne : j ≠ numRealVars := by omega
          simp only [hne, ↓reduceIte]
        · intro _ _; rfl
      rw [hdot_eq, ← dot_eq_of_zero_above hreal_le hv_art]
      exact hsat i hi
  · intro v hsat
    let rawObj : Array Rat := Array.ofFn fun (j : Fin (numRealVars + 1)) =>
      if j.val < prob.objective.size then -(senseSign prob.sense * prob.objective.getD j.val 0) else 0
    have hinv := priceObjAux_obj_invariant (rows := p2.constraints) (basis := p2.basis)
      (rawObj := rawObj) (numVars := numRealVars) (k := p2.constraints.size)
      (Nat.le_refl _) (by simp [rawObj]) hsat
    have hp2_obj_eq : tableauObjVal p2 v = rawObj.getD numRealVars 0 - dot rawObj v numRealVars := by
      exact hinv
    rw [hp2_obj_eq]
    have hrhs0 : rawObj.getD numRealVars 0 = 0 := by
      dsimp only [rawObj]
      rw [getD_ofFn _ numRealVars 0 (Nat.lt_succ_self numRealVars)]
      have hnot : ¬ (numRealVars < prob.objective.size) := by omega
      simp only [hnot, ↓reduceIte]
    rw [hrhs0]
    have hdot_raw : dot rawObj v numRealVars = -(senseSign prob.sense * objVal prob v) := by
      unfold objVal
      suffices ∀ k ≤ numRealVars,
          dot rawObj v k = -(senseSign prob.sense * dot prob.objective v (min k prob.objective.size)) by
        have h := this numRealVars (Nat.le_refl _)
        have hmin : min numRealVars prob.objective.size = prob.objective.size := by omega
        rw [hmin] at h
        exact h
      intro k hk
      induction k with
      | zero => simp [dot]
      | succ m ihm =>
        simp only [dot]
        rw [ihm (by omega)]
        dsimp only [rawObj]
        rw [getD_ofFn _ m 0 (by omega)]
        by_cases hmlt : m < prob.objective.size
        · simp only [hmlt, ↓reduceIte]
          have hmin1 : min m prob.objective.size = m := by omega
          have hmin2 : min (m + 1) prob.objective.size = m + 1 := by omega
          rw [hmin1, hmin2]
          simp only [dot]; grind
        · simp only [hmlt, ↓reduceIte]
          have hmin1 : min m prob.objective.size = prob.objective.size := by omega
          have hmin2 : min (m + 1) prob.objective.size = prob.objective.size := by omega
          rw [hmin1, hmin2]; grind
    rw [hdot_raw]; grind

/-! ## 9. 線形計画問題 (`LPProblem`) の意味論と `buildInitialSetup` の健全性 -/

/-- 割り当て `x` が 1 つの線形制約 `c` を満たす -/
def satisfiesConstraint (n : Nat) (c : Constraint) (x : Nat → Rat) : Prop :=
  match c.rel with
  | .le => dot c.coeffs x n ≤ c.rhs
  | .ge => c.rhs ≤ dot c.coeffs x n
  | .eq => dot c.coeffs x n = c.rhs

/-- 割り当て `x` が線形計画問題 `prob` の実行可能解である（非負条件 + 全制約充足） -/
def Feasible (prob : LPProblem) (x : Nat → Rat) : Prop :=
  (∀ j < prob.objective.size, 0 ≤ x j) ∧
  (∀ i (h : i < prob.constraints.size), satisfiesConstraint prob.objective.size prob.constraints[i] x)

/-- 割り当て `x` が線形計画問題 `prob` の大域的最適解である -/
def IsOptimal (prob : LPProblem) (x : Nat → Rat) : Prop :=
  Feasible prob x ∧
  ∀ y : Nat → Rat, Feasible prob y →
    match prob.sense with
    | .maximize => objVal prob y ≤ objVal prob x
    | .minimize => objVal prob x ≤ objVal prob y

/-- 線形計画問題 `prob` が非有界である -/
def IsUnbounded (prob : LPProblem) : Prop :=
  ∀ M : Rat, ∃ y : Nat → Rat, Feasible prob y ∧
    match prob.sense with
    | .maximize => M < objVal prob y
    | .minimize => objVal prob y < M

/-- 制約正規化の性質: 右辺は非負となり、制約の充足条件は完全に同値 -/
theorem normalizeConstraint_rhs_nonneg (n : Nat) (c : Constraint) :
    0 ≤ (normalizeConstraint n c).rhs := by
  unfold normalizeConstraint
  by_cases hneg : c.rhs < 0
  · simp only [hneg, ↓reduceIte]
    exact Rat.le_of_lt (rat_neg_pos hneg)
  · simp only [hneg, ↓reduceIte]
    exact rat_le_of_not_lt hneg

theorem normalizeConstraint_satisfies_iff (n : Nat) (c : Constraint) (x : Nat → Rat) :
    satisfiesConstraint n (normalizeConstraint n c) x ↔ satisfiesConstraint n c x := by
  have hdot_pad : dot (Array.ofFn (n := n) fun i => c.coeffs.getD i.val 0) x n = dot c.coeffs x n :=
    dot_congr (fun j hj => by rw [getD_ofFn _ j 0 hj]) (fun _ _ => rfl)
  unfold normalizeConstraint
  by_cases hneg : c.rhs < 0
  · simp only [hneg, ↓reduceIte]
    have hdot_neg : dot ((Array.ofFn (n := n) fun i => c.coeffs.getD i.val 0).map (- ·)) x n =
        - dot c.coeffs x n := by
      rw [dot_neg_map _ x n (by simp), hdot_pad]
    cases hrel : c.rel with
    | le =>
      simp only [satisfiesConstraint, hrel, hdot_neg]
      constructor
      · intro h
        have := rat_neg_le_neg h
        rw [Rat.neg_neg, Rat.neg_neg] at this
        exact this
      · intro h; exact rat_neg_le_neg h
    | ge =>
      simp only [satisfiesConstraint, hrel, hdot_neg]
      constructor
      · intro h
        have := rat_neg_le_neg h
        rw [Rat.neg_neg, Rat.neg_neg] at this
        exact this
      · intro h; exact rat_neg_le_neg h
    | eq =>
      simp only [satisfiesConstraint, hrel, hdot_neg]
      constructor
      · intro h
        have := congrArg (- ·) h
        rw [Rat.neg_neg, Rat.neg_neg] at this
        exact this
      · intro h; rw [h]
  · simp only [hneg, ↓reduceIte]
    cases hrel : c.rel <;> simp only [satisfiesConstraint, hrel, hdot_pad]

/-- `countSlackBefore` / `countArtBefore` の単調性補題 -/
theorem countSlackBefore_mono (cs : Array Constraint) {i j : Nat} (hij : i ≤ j) :
    countSlackBefore cs i ≤ countSlackBefore cs j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact Nat.le_refl 0
  | succ m ih =>
    by_cases him : i = m + 1
    · subst him; exact Nat.le_refl _
    · simp only [countSlackBefore]
      have := ih (by omega)
      omega

theorem countSlackBefore_lt {cs : Array Constraint} {i j : Nat}
    (hij : i < j) (hi : i < cs.size) (hs : hasSlack cs[i].rel = true) :
    countSlackBefore cs i < countSlackBefore cs j := by
  have hstep : countSlackBefore cs i < countSlackBefore cs (i + 1) := by
    simp only [countSlackBefore, hi, ↓reduceDIte, hs, ↓reduceIte]
    omega
  exact Nat.lt_of_lt_of_le hstep (countSlackBefore_mono cs (by omega))

theorem countArtBefore_mono (cs : Array Constraint) {i j : Nat} (hij : i ≤ j) :
    countArtBefore cs i ≤ countArtBefore cs j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact Nat.le_refl 0
  | succ m ih =>
    by_cases him : i = m + 1
    · subst him; exact Nat.le_refl _
    · simp only [countArtBefore]
      have := ih (by omega)
      omega

theorem countArtBefore_lt {cs : Array Constraint} {i j : Nat}
    (hij : i < j) (hi : i < cs.size) (ha : hasArt cs[i].rel = true) :
    countArtBefore cs i < countArtBefore cs j := by
  have hstep : countArtBefore cs i < countArtBefore cs (i + 1) := by
    simp only [countArtBefore, hi, ↓reduceDIte, ha, ↓reduceIte]
    omega
  exact Nat.lt_of_lt_of_le hstep (countArtBefore_mono cs (by omega))

/-- Phase 1 目的値用の補助: 添字範囲 `[lo, hi)` の和 `∑_{j=lo}^{hi-1} v j` -/
private def sumRange (v : Nat → Rat) (lo : Nat) : Nat → Rat
  | 0 => 0
  | k + 1 => sumRange v lo k + v (lo + k)

private theorem sumRange_nonneg {v : Nat → Rat} {lo len : Nat}
    (hnn : ∀ j, lo ≤ j → j < lo + len → 0 ≤ v j) :
    0 ≤ sumRange v lo len := by
  induction len with
  | zero => exact Rat.le_refl
  | succ k ih =>
    simp only [sumRange]
    exact rat_add_nonneg
      (ih (fun j h1 h2 => hnn j h1 (by omega)))
      (hnn (lo + k) (by omega) (by omega))

private theorem sumRange_eq_zero_of_zero {v : Nat → Rat} {lo len : Nat}
    (hz : ∀ j, lo ≤ j → j < lo + len → v j = 0) :
    sumRange v lo len = 0 := by
  induction len with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun j h1 h2 => hz j h1 (by omega)), hz (lo + k) (by omega) (by omega), Rat.add_zero]

private theorem eq_zero_of_sumRange_eq_zero {v : Nat → Rat} {lo len : Nat}
    (hnn : ∀ j, lo ≤ j → j < lo + len → 0 ≤ v j)
    (hsum : sumRange v lo len = 0) :
    ∀ j, lo ≤ j → j < lo + len → v j = 0 := by
  induction len with
  | zero => intro j h1 h2; omega
  | succ k ih =>
    simp only [sumRange] at hsum
    have h1 : 0 ≤ sumRange v lo k := sumRange_nonneg (fun j a b => hnn j a (by omega))
    have h2 : 0 ≤ v (lo + k) := hnn (lo + k) (by omega) (by omega)
    have hprev0 : sumRange v lo k = 0 := by
      have hle : sumRange v lo k ≤ 0 := by
        have := (Rat.add_le_add_left (c := sumRange v lo k)).mpr h2
        rw [Rat.add_zero, hsum] at this
        exact this
      exact rat_le_antisymm hle h1
    have hlast0 : v (lo + k) = 0 := by
      rw [hprev0, Rat.zero_add] at hsum
      exact hsum
    intro j hj1 hj2
    by_cases hjk : j = lo + k
    · subst hjk; exact hlast0
    · exact ih (fun j' a b => hnn j' a (by omega)) hprev0 j hj1 (by omega)

/-- 元の実行可能解 `x` からスラック/サープラス変数の値を検索する補助関数 -/
private def slackValForCol (n : Nat) (cs : Array Constraint) (x : Nat → Rat)
    (j i remaining : Nat) : Rat :=
  match remaining with
  | 0 => 0
  | rem + 1 =>
    if h : i < cs.size then
      let c := cs[i]
      if hasSlack c.rel && n + countSlackBefore cs i == j then
        match c.rel with
        | .le => c.rhs - dot c.coeffs x n
        | .ge => dot c.coeffs x n - c.rhs
        | .eq => 0
      else
        slackValForCol n cs x j (i + 1) rem
    else
      0

private theorem slackValForCol_at {n : Nat} {cs : Array Constraint} {x : Nat → Rat}
    {r start rem : Nat}
    (hsum : start + rem = cs.size)
    (hr1 : start ≤ r) (hr2 : r < cs.size)
    (hs : hasSlack cs[r].rel = true) :
    slackValForCol n cs x (n + countSlackBefore cs r) start rem =
      match cs[r].rel with
      | .le => cs[r].rhs - dot cs[r].coeffs x n
      | .ge => dot cs[r].coeffs x n - cs[r].rhs
      | .eq => 0 := by
  induction rem generalizing start with
  | zero => omega
  | succ m ih =>
    have hst : start < cs.size := by omega
    simp only [slackValForCol, hst, ↓reduceDIte]
    by_cases hsr : start = r
    · subst hsr
      simp only [hs, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    · by_cases hss : hasSlack cs[start].rel = true
      · have hlt : start < r := by omega
        have hclt := countSlackBefore_lt hlt hst hss
        have hbeq : (n + countSlackBefore cs start == n + countSlackBefore cs r) = false :=
          beq_false_of_ne (by omega)
        simp only [hss, hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ih (start := start + 1) (by omega) (by omega)
      · have hsf : hasSlack cs[start].rel = false := by
          cases h : hasSlack cs[start].rel
          · rfl
          · exact absurd h hss
        simp only [hsf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ih (start := start + 1) (by omega) (by omega)

private theorem slackValForCol_nonneg {n : Nat} {cs : Array Constraint} {x : Nat → Rat}
    (hsat : ∀ i (h : i < cs.size), satisfiesConstraint n cs[i] x)
    (j start rem : Nat) :
    0 ≤ slackValForCol n cs x j start rem := by
  induction rem generalizing start with
  | zero => exact Rat.le_refl
  | succ m ih =>
    simp only [slackValForCol]
    by_cases hst : start < cs.size
    · simp only [hst, ↓reduceDIte]
      by_cases hcond : (hasSlack cs[start].rel && (n + countSlackBefore cs start == j)) = true
      · simp only [hcond, ↓reduceIte]
        have hsat_s := hsat start hst
        cases hrel : cs[start].rel with
        | le =>
          simp only [satisfiesConstraint, hrel] at hsat_s
          exact rat_sub_nonneg.mpr hsat_s
        | ge =>
          simp only [satisfiesConstraint, hrel] at hsat_s
          exact rat_sub_nonneg.mpr hsat_s
        | eq => exact Rat.le_refl
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact ih (start + 1)
    · simp only [hst, ↓reduceDIte]
      exact Rat.le_refl

private theorem slackValForCol_zero_of_ge {n : Nat} {cs : Array Constraint} {x : Nat → Rat}
    {j start rem : Nat}
    (hge : n + countSlackBefore cs cs.size ≤ j) :
    slackValForCol n cs x j start rem = 0 := by
  induction rem generalizing start with
  | zero => rfl
  | succ m ih =>
    simp only [slackValForCol]
    by_cases hst : start < cs.size
    · simp only [hst, ↓reduceDIte]
      by_cases hss : hasSlack cs[start].rel = true
      · have hlt := countSlackBefore_lt hst hst hss
        have hbeq : (n + countSlackBefore cs start == j) = false := beq_false_of_ne (by omega)
        simp only [hss, hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ih (start := start + 1)
      · have hsf : hasSlack cs[start].rel = false := by
          cases h : hasSlack cs[start].rel
          · rfl
          · exact absurd h hss
        simp only [hsf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ih (start := start + 1)
    · simp only [hst, ↓reduceDIte]

/-- 制約行 `i` と割り当て `v` の内積を「決定変数部分 + スラック/人為変数項」に展開する -/
private theorem initRow_dot_eq (prob : LPProblem) (v : Nat → Rat)
    {i : Nat} (hi : i < prob.constraints.size) :
    let setup := buildInitialSetup prob
    let n := prob.objective.size
    let cs := prob.constraints.map (normalizeConstraint n)
    have hics : i < cs.size := by simp [cs, hi]
    let c := cs[i]
    let sCol := n + countSlackBefore cs i
    let aCol := setup.numRealVars + countArtBefore cs i
    dot (setup.tableau.constraints.getD i #[]) v setup.tableau.numVars =
      dot c.coeffs v n +
      match c.rel with
      | .le => v sCol
      | .ge => -v sCol + v aCol
      | .eq => v aCol := by
  intro setup n cs hics c sCol aCol
  have hnumReal : setup.numRealVars = n + countSlackBefore cs cs.size := rfl
  have htotal : setup.tableau.numVars = setup.numRealVars + countArtBefore cs cs.size := rfl
  have hrow_at : ∀ j < setup.tableau.numVars,
      (setup.tableau.constraints.getD i #[]).getD j 0 =
        if j < n then c.coeffs.getD j 0
        else match c.rel with
          | .le => if j = sCol then 1 else 0
          | .ge => if j = sCol then -1 else if j = aCol then 1 else 0
          | .eq => if j = aCol then 1 else 0 := by
    intro j hj
    have hj1 : j < n + countSlackBefore cs cs.size + countArtBefore cs cs.size + 1 := by
      rw [htotal, hnumReal] at hj; omega
    have hjne : j ≠ prob.objective.size + countSlackBefore cs cs.size + countArtBefore cs cs.size := by
      rw [htotal, hnumReal] at hj; dsimp only [n] at hj; omega
    dsimp only [setup, buildInitialSetup]
    rw [getD_ofFn _ i #[] hics, getD_ofFn _ j 0 hj1]
    simp only [beq_iff_eq]
    have hne' : ¬ (j = prob.objective.size +
        countSlackBefore (Array.map (normalizeConstraint prob.objective.size) prob.constraints)
          (Array.map (normalizeConstraint prob.objective.size) prob.constraints).size +
        countArtBefore (Array.map (normalizeConstraint prob.objective.size) prob.constraints)
          (Array.map (normalizeConstraint prob.objective.size) prob.constraints).size) := hjne
    simp only [hne', ↓reduceIte]
    rfl
  let row := setup.tableau.constraints.getD i #[]
  have hsplit : ∀ k ≤ setup.tableau.numVars, n ≤ k →
      dot row v k = dot c.coeffs v n +
        match c.rel with
        | .le => if sCol < k then v sCol else 0
        | .ge => (if sCol < k then -v sCol else 0) + (if aCol < k then v aCol else 0)
        | .eq => if aCol < k then v aCol else 0 := by
    intro k hk hnk
    induction k with
    | zero =>
      have hn0 : n = 0 := by omega
      have hs0 : ¬ (sCol < 0) := Nat.not_lt_zero _
      have ha0 : ¬ (aCol < 0) := Nat.not_lt_zero _
      rw [hn0]
      cases c.rel <;> simp only [dot, hs0, ha0, ↓reduceIte] <;> grind
    | succ m ih =>
      by_cases hnm : n = m + 1
      · have hdot_n : dot row v (m + 1) = dot c.coeffs v n := by
          rw [← hnm]
          apply dot_congr
          · intro j hj
            rw [hrow_at j (by omega)]
            simp only [hj, ↓reduceIte]
          · intro _ _; rfl
        have hs_not : ¬ (sCol < m + 1) := by dsimp only [sCol]; omega
        have ha_not : ¬ (aCol < m + 1) := by dsimp only [aCol]; omega
        rw [hdot_n]
        cases c.rel <;> simp only [hs_not, ha_not, ↓reduceIte] <;> grind
      · have hle : n ≤ m := by omega
        simp only [dot]
        rw [ih (by omega) hle]
        rw [hrow_at m (by omega)]
        have hmn : ¬ (m < n) := by omega
        simp only [hmn, ↓reduceIte]
        cases hrel : c.rel with
        | le =>
          by_cases hms : m = sCol
          · rw [hms]
            simp only [Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte]; grind
          · have hiff : (sCol < m + 1) ↔ (sCol < m) := by omega
            simp only [hms, ↓reduceIte, Rat.zero_mul, Rat.add_zero]
            by_cases hlt : sCol < m
            · have hlt' := hiff.mpr hlt; simp only [hlt, hlt', ↓reduceIte]
            · have hlt' : ¬ (sCol < m + 1) := fun h => hlt (hiff.mp h); simp only [hlt, hlt', ↓reduceIte]
        | ge =>
          have hsa : sCol < aCol := by
            have hhs : hasSlack c.rel = true := by simp [hasSlack, hrel]
            have := countSlackBefore_lt hics hics hhs
            dsimp only [sCol, aCol]; rw [hnumReal]; omega
          by_cases hms : m = sCol
          · rw [hms]
            have h3 : ¬ (aCol < sCol) := by omega
            have h4 : ¬ (aCol < sCol + 1) := by omega
            simp only [Nat.lt_irrefl, Nat.lt_succ_self, h3, h4, ↓reduceIte]; grind
          · by_cases hma : m = aCol
            · rw [hma]
              have hne : ¬ (aCol = sCol) := by omega
              have h2 : sCol < aCol + 1 := by omega
              simp only [hne, hsa, h2, Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte]; grind
            · simp only [hms, hma, ↓reduceIte, Rat.zero_mul, Rat.add_zero]
              have hiff1 : (sCol < m + 1) ↔ (sCol < m) := by omega
              have hiff2 : (aCol < m + 1) ↔ (aCol < m) := by omega
              by_cases hs1 : sCol < m <;> by_cases ha1 : aCol < m
              · simp only [hs1, ha1, hiff1.mpr hs1, hiff2.mpr ha1, ↓reduceIte]
              · have ha2 : ¬ (aCol < m + 1) := fun h => ha1 (hiff2.mp h)
                simp only [hs1, ha1, hiff1.mpr hs1, ha2, ↓reduceIte]
              · have hs2 : ¬ (sCol < m + 1) := fun h => hs1 (hiff1.mp h)
                simp only [hs1, ha1, hs2, hiff2.mpr ha1, ↓reduceIte]
              · have hs2 : ¬ (sCol < m + 1) := fun h => hs1 (hiff1.mp h)
                have ha2 : ¬ (aCol < m + 1) := fun h => ha1 (hiff2.mp h)
                simp only [hs1, ha1, hs2, ha2, ↓reduceIte]
        | eq =>
          by_cases hma : m = aCol
          · rw [hma]
            simp only [Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte]; grind
          · have hiff : (aCol < m + 1) ↔ (aCol < m) := by omega
            simp only [hma, ↓reduceIte, Rat.zero_mul, Rat.add_zero]
            by_cases hlt : aCol < m
            · have hlt' := hiff.mpr hlt; simp only [hlt, hlt', ↓reduceIte]
            · have hlt' : ¬ (aCol < m + 1) := fun h => hlt (hiff.mp h); simp only [hlt, hlt', ↓reduceIte]
  have hmain := hsplit setup.tableau.numVars (Nat.le_refl _) (by rw [htotal, hnumReal]; omega)
  rw [hmain]
  cases hrel : c.rel with
  | le =>
    have hs : hasSlack c.rel = true := by simp [hasSlack, hrel]
    have hlt : sCol < setup.tableau.numVars := by
      have := countSlackBefore_lt hics hics hs
      dsimp only [sCol]; rw [htotal, hnumReal]; omega
    simp only [hlt, ↓reduceIte]
  | ge =>
    have hs : hasSlack c.rel = true := by simp [hasSlack, hrel]
    have ha : hasArt c.rel = true := by simp [hasArt, hrel]
    have hlt1 : sCol < setup.tableau.numVars := by
      have := countSlackBefore_lt hics hics hs
      dsimp only [sCol]; rw [htotal, hnumReal]; omega
    have hlt2 : aCol < setup.tableau.numVars := by
      have := countArtBefore_lt hics hics ha
      dsimp only [aCol]; rw [htotal]; omega
    simp only [hlt1, hlt2, ↓reduceIte]
  | eq =>
    have ha : hasArt c.rel = true := by simp [hasArt, hrel]
    have hlt : aCol < setup.tableau.numVars := by
      have := countArtBefore_lt hics hics ha
      dsimp only [aCol]; rw [htotal]; omega
    simp only [hlt, ↓reduceIte]

/-- `buildInitialSetup` の完全な健全性まとめ -/
theorem buildInitialSetup_valid (prob : LPProblem) :
    let setup := buildInitialSetup prob
    ValidTableau setup.tableau ∧
    setup.numDecisionVars = prob.objective.size ∧
    prob.objective.size ≤ setup.numRealVars ∧
    setup.numRealVars ≤ setup.tableau.numVars ∧
    (setup.hasArtificial = false → setup.tableau.numVars = setup.numRealVars) := by
  let setup := buildInitialSetup prob
  let n := prob.objective.size
  let cs := prob.constraints.map (normalizeConstraint n)
  let numSlack := countSlackBefore cs cs.size
  let numArt := countArtBefore cs cs.size
  have hnumReal : setup.numRealVars = n + numSlack := rfl
  have htotal : setup.tableau.numVars = setup.numRealVars + numArt := rfl
  have hcsize : setup.tableau.constraints.size = cs.size := by simp [setup, buildInitialSetup, cs]
  have hbsize : setup.tableau.basis.size = cs.size := by simp [setup, buildInitialSetup, cs]
  have hbasis_lt : ∀ i < setup.tableau.basis.size, setup.tableau.basis.getD i 0 < setup.tableau.numVars := by
    intro i hi
    rw [hbsize] at hi
    dsimp only [setup, buildInitialSetup]
    rw [getD_ofFn _ i 0 hi]
    cases hrel : cs[i].rel with
    | le =>
      have hs : hasSlack cs[i].rel = true := by simp [hasSlack, hrel]
      have := countSlackBefore_lt hi hi hs
      change n + countSlackBefore cs i < n + numSlack + numArt
      omega
    | ge =>
      have ha : hasArt cs[i].rel = true := by simp [hasArt, hrel]
      have := countArtBefore_lt hi hi ha
      change n + numSlack + countArtBefore cs i < n + numSlack + numArt
      omega
    | eq =>
      have ha : hasArt cs[i].rel = true := by simp [hasArt, hrel]
      have := countArtBefore_lt hi hi ha
      change n + numSlack + countArtBefore cs i < n + numSlack + numArt
      omega
  have hunit : ∀ i < setup.tableau.constraints.size, ∀ k < setup.tableau.constraints.size,
      (setup.tableau.constraints.getD k #[]).getD (setup.tableau.basis.getD i 0) 0 =
        if k = i then 1 else 0 := by
    intro i hi k hk
    rw [hcsize] at hi hk
    have hbi_lt : setup.tableau.basis.getD i 0 < setup.tableau.numVars :=
      hbasis_lt i (by rw [hbsize]; exact hi)
    have hbi_eq : setup.tableau.basis.getD i 0 =
        match cs[i].rel with
        | .le => n + countSlackBefore cs i
        | .ge => setup.numRealVars + countArtBefore cs i
        | .eq => setup.numRealVars + countArtBefore cs i := by
      dsimp only [setup, buildInitialSetup]
      rw [getD_ofFn _ i 0 hi]
      rfl
    have hbi_ge_n : n ≤ setup.tableau.basis.getD i 0 := by
      rw [hbi_eq]
      cases cs[i].rel <;> dsimp only
      · exact Nat.le_add_right n _
      · rw [hnumReal]; exact Nat.le_trans (Nat.le_add_right n _) (Nat.le_add_right _ _)
      · rw [hnumReal]; exact Nat.le_trans (Nat.le_add_right n _) (Nat.le_add_right _ _)
    have hbi_lt' : setup.tableau.basis.getD i 0 < n + numSlack + numArt := by
      rw [htotal, hnumReal] at hbi_lt; exact hbi_lt
    have hbi_lt1 : setup.tableau.basis.getD i 0 < n + numSlack + numArt + 1 := by omega
    have hne_rhs : (setup.tableau.basis.getD i 0 == n + numSlack + numArt) = false :=
      beq_false_of_ne (by omega)
    have hnot_n : ¬ (setup.tableau.basis.getD i 0 < n) := by omega
    have hrow_k : setup.tableau.constraints.getD k #[] =
        Array.ofFn fun (j : Fin (n + numSlack + numArt + 1)) =>
          if j.val == n + numSlack + numArt then cs[k].rhs
          else if j.val < n then cs[k].coeffs.getD j.val 0
          else match cs[k].rel with
            | .le => if j.val == n + countSlackBefore cs k then 1 else 0
            | .ge => if j.val == n + countSlackBefore cs k then -1
                     else if j.val == setup.numRealVars + countArtBefore cs k then 1 else 0
            | .eq => if j.val == setup.numRealVars + countArtBefore cs k then 1 else 0 := by
      dsimp only [setup, buildInitialSetup]
      rw [getD_ofFn _ k #[] hk]
      rfl
    rw [hrow_k, getD_ofFn _ (setup.tableau.basis.getD i 0) 0 hbi_lt1]
    simp only [hne_rhs, Bool.false_eq_true, hnot_n, ↓reduceIte, beq_iff_eq]
    by_cases hki : k = i
    · subst hki
      rw [hbi_eq]
      cases hrel : cs[k].rel with
      | le => simp
      | ge =>
        have hs : hasSlack cs[k].rel = true := by simp [hasSlack, hrel]
        have hlt := countSlackBefore_lt hk hk hs
        have hne : setup.numRealVars + countArtBefore cs k ≠ n + countSlackBefore cs k := by
          rw [hnumReal]; omega
        simp [hne]
      | eq => simp
    · rw [hbi_eq]
      have hne_s : ∀ (hsi : hasSlack cs[i].rel = true) (hsk : hasSlack cs[k].rel = true),
          n + countSlackBefore cs i ≠ n + countSlackBefore cs k := by
        intro hsi hsk
        by_cases hlt : i < k
        · have := countSlackBefore_lt hlt hi hsi; omega
        · have hlt' : k < i := by omega
          have := countSlackBefore_lt hlt' hk hsk; omega
      have hne_a : ∀ (hai : hasArt cs[i].rel = true) (hak : hasArt cs[k].rel = true),
          setup.numRealVars + countArtBefore cs i ≠ setup.numRealVars + countArtBefore cs k := by
        intro hai hak
        by_cases hlt : i < k
        · have := countArtBefore_lt hlt hi hai; omega
        · have hlt' : k < i := by omega
          have := countArtBefore_lt hlt' hk hak; omega
      have hsi_lt_real : hasSlack cs[i].rel = true → n + countSlackBefore cs i < setup.numRealVars := by
        intro hsi; have := countSlackBefore_lt hi hi hsi; rw [hnumReal]; omega
      have hsk_lt_real : hasSlack cs[k].rel = true → n + countSlackBefore cs k < setup.numRealVars := by
        intro hsk; have := countSlackBefore_lt hk hk hsk; rw [hnumReal]; omega
      cases hri : cs[i].rel <;> cases hrk : cs[k].rel
      · have h1 := hne_s (by simp [hasSlack, hri]) (by simp [hasSlack, hrk])
        simp only [hki, h1, ↓reduceIte]
      · have h1 := hne_s (by simp [hasSlack, hri]) (by simp [hasSlack, hrk])
        have h2 := hsi_lt_real (by simp [hasSlack, hri])
        have h3 : n + countSlackBefore cs i ≠ setup.numRealVars + countArtBefore cs k := by omega
        simp only [hki, h1, h3, ↓reduceIte]
      · have h2 := hsi_lt_real (by simp [hasSlack, hri])
        have h3 : n + countSlackBefore cs i ≠ setup.numRealVars + countArtBefore cs k := by omega
        simp only [hki, h3, ↓reduceIte]
      · have h2 := hsk_lt_real (by simp [hasSlack, hrk])
        have h3 : setup.numRealVars + countArtBefore cs i ≠ n + countSlackBefore cs k := by omega
        simp only [hki, h3, ↓reduceIte]
      · have h1 := hne_a (by simp [hasArt, hri]) (by simp [hasArt, hrk])
        have h2 := hsk_lt_real (by simp [hasSlack, hrk])
        have h3 : setup.numRealVars + countArtBefore cs i ≠ n + countSlackBefore cs k := by omega
        simp only [hki, h1, h3, ↓reduceIte]
      · have h1 := hne_a (by simp [hasArt, hri]) (by simp [hasArt, hrk])
        simp only [hki, h1, ↓reduceIte]
      · have h2 := hsk_lt_real (by simp [hasSlack, hrk])
        have h3 : setup.numRealVars + countArtBefore cs i ≠ n + countSlackBefore cs k := by omega
        simp only [hki, h3, ↓reduceIte]
      · have h1 := hne_a (by simp [hasArt, hri]) (by simp [hasArt, hrk])
        have h2 := hsk_lt_real (by simp [hasSlack, hrk])
        have h3 : setup.numRealVars + countArtBefore cs i ≠ n + countSlackBefore cs k := by omega
        simp only [hki, h1, h3, ↓reduceIte]
      · have h1 := hne_a (by simp [hasArt, hri]) (by simp [hasArt, hrk])
        simp only [hki, h1, ↓reduceIte]
  have hwf : WellFormed setup.tableau := {
    basis_size := by rw [hbsize, hcsize]
    obj_size := by
      dsimp only [setup, buildInitialSetup, priceObj]
      rw [priceObjAux_size]
      split <;> simp
    row_size := by
      intro i hi
      rw [hcsize] at hi
      dsimp only [setup, buildInitialSetup]
      rw [getD_ofFn _ i #[] hi]
      simp
    basis_lt := hbasis_lt
  }
  have hcan : CanonicalBasis setup.tableau := {
    unit_col := hunit
    obj_zero := by
      intro i hi
      dsimp only [setup, buildInitialSetup, priceObj]
      have hraw_sz :
          (if (numArt > 0) then
            Array.ofFn fun (j : Fin (setup.tableau.numVars + 1)) =>
              if setup.numRealVars ≤ j.val && j.val < setup.tableau.numVars then (1 : Rat) else 0
          else
            let sign : Rat := match prob.sense with | .maximize => 1 | .minimize => -1
            Array.ofFn fun (j : Fin (setup.tableau.numVars + 1)) =>
              if j.val < n then -(sign * prob.objective.getD j.val 0) else 0).size =
          setup.tableau.numVars + 1 := by split <;> simp
      exact priceObjAux_zero (numVars := setup.tableau.numVars) (Nat.le_refl _) hraw_sz
        (fun idx hidx => hbasis_lt idx (by rw [hbsize, ← hcsize]; exact hidx))
        hunit i hi
  }
  have hpf : PrimalFeasible setup.tableau := by
    intro i hi
    rw [hcsize] at hi
    change 0 ≤ (setup.tableau.constraints.getD i #[]).getD setup.tableau.numVars 0
    dsimp only [setup, buildInitialSetup]
    rw [getD_ofFn _ i #[] hi, getD_ofFn _ _ 0 (Nat.lt_succ_self _)]
    simp only [beq_self_eq_true, ↓reduceIte]
    have hi' : i < prob.constraints.size := by simpa [cs] using hi
    have hcs_i : cs[i] = normalizeConstraint n prob.constraints[i] := by simp [cs]
    change 0 ≤ cs[i].rhs
    rw [hcs_i]
    exact normalizeConstraint_rhs_nonneg n prob.constraints[i]
  refine ⟨⟨hwf, hcan, hpf⟩, rfl, ?_, ?_, ?_⟩
  · change n ≤ setup.numRealVars; rw [hnumReal]; omega
  · change setup.numRealVars ≤ setup.tableau.numVars; rw [htotal]; omega
  · intro hnoart
    have h0 : numArt = 0 := by
      change decide (numArt > 0) = false at hnoart
      simp only [decide_eq_false_iff_not] at hnoart
      omega
    change setup.tableau.numVars = setup.numRealVars
    rw [htotal, h0, Nat.add_zero]

/-- 元の実行可能解 `x` を初期タブローの非負解 `v`（人為変数 = 0）へ拡張する -/
theorem buildInitialSetup_extend_feasible {prob : LPProblem} {x : Nat → Rat}
    (hfeas : Feasible prob x) :
    let setup := buildInitialSetup prob
    ∃ v : Nat → Rat,
      (∀ j < setup.tableau.numVars, 0 ≤ v j) ∧
      (∀ j, setup.numRealVars ≤ j → j < setup.tableau.numVars → v j = 0) ∧
      (∀ j < prob.objective.size, v j = x j) ∧
      SatisfiesTableau setup.tableau v := by
  let setup := buildInitialSetup prob
  let n := prob.objective.size
  let cs := prob.constraints.map (normalizeConstraint n)
  let v : Nat → Rat := fun j =>
    if j < n then x j
    else slackValForCol n cs x j 0 cs.size
  have hcs_sat : ∀ i (h : i < cs.size), satisfiesConstraint n cs[i] x := by
    intro i hi
    have hi' : i < prob.constraints.size := by simpa [cs] using hi
    have hcs_i : cs[i] = normalizeConstraint n prob.constraints[i] := by simp [cs]
    rw [hcs_i]
    exact (normalizeConstraint_satisfies_iff n prob.constraints[i] x).mpr (hfeas.2 i hi')
  have hnumReal : setup.numRealVars = n + countSlackBefore cs cs.size := rfl
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · intro j _
    dsimp only [v]
    by_cases hjn : j < n
    · simp only [hjn, ↓reduceIte]; exact hfeas.1 j hjn
    · simp only [hjn, ↓reduceIte]; exact slackValForCol_nonneg hcs_sat j 0 cs.size
  · intro j hj1 _
    dsimp only [v]
    have hnot : ¬ (j < n) := by rw [hnumReal] at hj1; omega
    simp only [hnot, ↓reduceIte]
    exact slackValForCol_zero_of_ge (by rw [← hnumReal]; exact hj1)
  · intro j hj
    dsimp only [v, n]
    simp only [hj, ↓reduceIte]
  · intro i hi
    have hi' : i < prob.constraints.size := by simpa [setup, buildInitialSetup] using hi
    have hics : i < cs.size := by simp [cs, hi']
    rw [initRow_dot_eq prob v hi']
    have hdot_x : dot cs[i].coeffs v n = dot cs[i].coeffs x n :=
      dot_congr (fun _ _ => rfl) (fun j hj => by dsimp only [v]; simp only [hj, ↓reduceIte])
    have hrhs_eq : (setup.tableau.constraints.getD i #[]).getD setup.tableau.numVars 0 = cs[i].rhs := by
      dsimp only [setup, buildInitialSetup]
      rw [getD_ofFn _ i #[] hics, getD_ofFn _ _ 0 (Nat.lt_succ_self _)]
      simp only [beq_self_eq_true, ↓reduceIte]
      rfl
    rw [hdot_x, hrhs_eq]
    have hsat_i := hcs_sat i hics
    cases hrel : cs[i].rel with
    | le =>
      have hs : hasSlack cs[i].rel = true := by simp [hasSlack, hrel]
      have hsc_ge : ¬ (n + countSlackBefore cs i < n) := by omega
      have hvs : v (n + countSlackBefore cs i) = cs[i].rhs - dot cs[i].coeffs x n := by
        dsimp only [v]
        simp only [hsc_ge, ↓reduceIte]
        rw [slackValForCol_at (by omega) (Nat.zero_le i) hics hs, hrel]
      rw [hvs]; grind
    | ge =>
      have hs : hasSlack cs[i].rel = true := by simp [hasSlack, hrel]
      have hsc_ge : ¬ (n + countSlackBefore cs i < n) := by omega
      have hvs : v (n + countSlackBefore cs i) = dot cs[i].coeffs x n - cs[i].rhs := by
        dsimp only [v]
        simp only [hsc_ge, ↓reduceIte]
        rw [slackValForCol_at (by omega) (Nat.zero_le i) hics hs, hrel]
      have hva : v (setup.numRealVars + countArtBefore cs i) = 0 := by
        dsimp only [v]
        have hnot : ¬ (setup.numRealVars + countArtBefore cs i < n) := by rw [hnumReal]; omega
        simp only [hnot, ↓reduceIte]
        exact slackValForCol_zero_of_ge (by rw [← hnumReal]; omega)
      rw [hvs, hva]; grind
    | eq =>
      have hva : v (setup.numRealVars + countArtBefore cs i) = 0 := by
        dsimp only [v]
        have hnot : ¬ (setup.numRealVars + countArtBefore cs i < n) := by rw [hnumReal]; omega
        simp only [hnot, ↓reduceIte]
        exact slackValForCol_zero_of_ge (by rw [← hnumReal]; omega)
      simp only [satisfiesConstraint, hrel] at hsat_i
      rw [hva, hsat_i, Rat.add_zero]

/-- 初期タブローの非負解（人為変数 = 0）は元の問題 `prob` の実行可能解である -/
theorem buildInitialSetup_project_feasible {prob : LPProblem} {v : Nat → Rat}
    (hv_nn : ∀ j < (buildInitialSetup prob).numRealVars, 0 ≤ v j)
    (hv_art : ∀ j, (buildInitialSetup prob).numRealVars ≤ j →
      j < (buildInitialSetup prob).tableau.numVars → v j = 0)
    (hsat : SatisfiesTableau (buildInitialSetup prob).tableau v) :
    Feasible prob v := by
  let setup := buildInitialSetup prob
  let n := prob.objective.size
  let cs := prob.constraints.map (normalizeConstraint n)
  have hnumReal : setup.numRealVars = n + countSlackBefore cs cs.size := rfl
  have htotal : setup.tableau.numVars = setup.numRealVars + countArtBefore cs cs.size := rfl
  have hn_le : n ≤ setup.numRealVars := by rw [hnumReal]; omega
  refine ⟨fun j hj => hv_nn j (by change j < setup.numRealVars; omega), ?_⟩
  intro i hi
  have hics : i < cs.size := by simp [cs, hi]
  have hrow := hsat i (by simpa [setup, buildInitialSetup] using hi)
  rw [initRow_dot_eq prob v hi] at hrow
  have hrhs_eq : (setup.tableau.constraints.getD i #[]).getD setup.tableau.numVars 0 = cs[i].rhs := by
    dsimp only [setup, buildInitialSetup]
    rw [getD_ofFn _ i #[] hics, getD_ofFn _ _ 0 (Nat.lt_succ_self _)]
    simp only [beq_self_eq_true, ↓reduceIte]
    rfl
  rw [hrhs_eq] at hrow
  have hcs_i : cs[i] = normalizeConstraint n prob.constraints[i] := by simp [cs]
  rw [← normalizeConstraint_satisfies_iff n prob.constraints[i] v, ← hcs_i]
  cases hrel : cs[i].rel with
  | le =>
    simp only [satisfiesConstraint, hrel]
    rw [hrel] at hrow
    have hs : hasSlack cs[i].rel = true := by simp [hasSlack, hrel]
    have hsc_lt : n + countSlackBefore cs i < setup.numRealVars := by
      have := countSlackBefore_lt hics hics hs; rw [hnumReal]; omega
    have hvs_nn : 0 ≤ v (n + countSlackBefore cs i) := hv_nn _ hsc_lt
    have hsub : 0 ≤ cs[i].rhs - dot cs[i].coeffs v n := by
      have : cs[i].rhs - dot cs[i].coeffs v n = v (n + countSlackBefore cs i) := by grind
      rw [this]; exact hvs_nn
    exact rat_sub_nonneg.mp hsub
  | ge =>
    simp only [satisfiesConstraint, hrel]
    rw [hrel] at hrow
    have hs : hasSlack cs[i].rel = true := by simp [hasSlack, hrel]
    have ha : hasArt cs[i].rel = true := by simp [hasArt, hrel]
    have hsc_lt : n + countSlackBefore cs i < setup.numRealVars := by
      have := countSlackBefore_lt hics hics hs; rw [hnumReal]; omega
    have hac_lt : setup.numRealVars + countArtBefore cs i < setup.tableau.numVars := by
      have := countArtBefore_lt hics hics ha; rw [htotal]; omega
    have hva0 : v (setup.numRealVars + countArtBefore cs i) = 0 :=
      hv_art _ (by change setup.numRealVars ≤ _; omega) hac_lt
    have hvs_nn : 0 ≤ v (n + countSlackBefore cs i) := hv_nn _ hsc_lt
    have hsub : 0 ≤ dot cs[i].coeffs v n - cs[i].rhs := by
      have : dot cs[i].coeffs v n - cs[i].rhs = v (n + countSlackBefore cs i) := by
        rw [hva0] at hrow; grind
      rw [this]; exact hvs_nn
    exact rat_sub_nonneg.mp hsub
  | eq =>
    simp only [satisfiesConstraint, hrel]
    rw [hrel] at hrow
    have ha : hasArt cs[i].rel = true := by simp [hasArt, hrel]
    have hac_lt : setup.numRealVars + countArtBefore cs i < setup.tableau.numVars := by
      have := countArtBefore_lt hics hics ha; rw [htotal]; omega
    have hva0 : v (setup.numRealVars + countArtBefore cs i) = 0 :=
      hv_art _ (by change setup.numRealVars ≤ _; omega) hac_lt
    rw [hva0, Rat.add_zero] at hrow
    exact hrow

/-- Phase 1 初期タブローの目的関数値は `-∑_{人為変数} v_j` に一致する -/
theorem buildInitialSetup_phase1_obj {prob : LPProblem}
    (hart : (buildInitialSetup prob).hasArtificial = true)
    {v : Nat → Rat} (hsat : SatisfiesTableau (buildInitialSetup prob).tableau v) :
    let setup := buildInitialSetup prob
    tableauObjVal setup.tableau v =
      - sumRange v setup.numRealVars (setup.tableau.numVars - setup.numRealVars) := by
  let setup := buildInitialSetup prob
  let rawObj : Array Rat := Array.ofFn fun (j : Fin (setup.tableau.numVars + 1)) =>
    if setup.numRealVars ≤ j.val && j.val < setup.tableau.numVars then 1 else 0
  have hinv := priceObjAux_obj_invariant
    (rows := setup.tableau.constraints) (basis := setup.tableau.basis)
    (rawObj := rawObj) (numVars := setup.tableau.numVars) (k := setup.tableau.constraints.size)
    (Nat.le_refl _) (by simp [rawObj]) hsat
  have htab_obj : tableauObjVal setup.tableau v =
      rawObj.getD setup.tableau.numVars 0 - dot rawObj v setup.tableau.numVars := by
    unfold tableauObjVal
    have heq : setup.tableau.objRow =
        priceObjAux setup.tableau.constraints setup.tableau.basis rawObj setup.tableau.constraints.size := by
      dsimp only [setup, buildInitialSetup, priceObj]
      congr 1
      have hflag : countArtBefore (prob.constraints.map (normalizeConstraint prob.objective.size))
          (prob.constraints.map (normalizeConstraint prob.objective.size)).size > 0 :=
        of_decide_eq_true hart
      simp only [hflag, ↓reduceIte]
      rfl
    rw [heq]; exact hinv
  change tableauObjVal setup.tableau v = _
  rw [htab_obj]
  have hrhs0 : rawObj.getD setup.tableau.numVars 0 = 0 := by
    dsimp only [rawObj]
    rw [getD_ofFn _ setup.tableau.numVars 0 (Nat.lt_succ_self _)]
    simp
  rw [hrhs0]
  have hreal_le : setup.numRealVars ≤ setup.tableau.numVars := (buildInitialSetup_valid prob).2.2.2.1
  have hdot_sum : ∀ k ≤ setup.tableau.numVars,
      dot rawObj v k =
        if k ≤ setup.numRealVars then 0
        else sumRange v setup.numRealVars (k - setup.numRealVars) := by
    intro k hk
    induction k with
    | zero => simp [dot]
    | succ m ih =>
      simp only [dot]
      rw [ih (by omega)]
      dsimp only [rawObj]
      rw [getD_ofFn _ m 0 (by omega)]
      by_cases hmlt : m < setup.numRealVars
      · have h1 : m ≤ setup.numRealVars := by omega
        have h2 : m + 1 ≤ setup.numRealVars := by omega
        have hcond : (decide (setup.numRealVars ≤ m) && decide (m < setup.tableau.numVars)) = false := by
          simp [Nat.not_le.mpr hmlt]
        simp only [h1, h2, hcond, Bool.false_eq_true, ↓reduceIte, Rat.zero_mul, Rat.add_zero]
      · have hge : setup.numRealVars ≤ m := by omega
        have hcond : (decide (setup.numRealVars ≤ m) && decide (m < setup.tableau.numVars)) = true := by
          simp [hge, show m < setup.tableau.numVars by omega]
        simp only [hcond, ↓reduceIte, Rat.one_mul]
        have hnot2 : ¬ (m + 1 ≤ setup.numRealVars) := by omega
        simp only [hnot2, ↓reduceIte]
        by_cases heq : m = setup.numRealVars
        · have hsub : m + 1 - setup.numRealVars = 1 := by omega
          rw [hsub, heq]
          simp only [Nat.le_refl, ↓reduceIte, sumRange, Nat.add_zero, Rat.zero_add]
        · have hnot1 : ¬ (m ≤ setup.numRealVars) := by omega
          have hsub : m + 1 - setup.numRealVars = (m - setup.numRealVars) + 1 := by omega
          have hadd : setup.numRealVars + (m - setup.numRealVars) = m := by omega
          simp only [hnot1, ↓reduceIte, hsub, sumRange, hadd]
  have hmain := hdot_sum setup.tableau.numVars (Nat.le_refl _)
  by_cases hle : setup.tableau.numVars ≤ setup.numRealVars
  · have hsub0 : setup.tableau.numVars - setup.numRealVars = 0 := by omega
    simp only [hle, ↓reduceIte] at hmain
    rw [hmain, hsub0, sumRange]; grind
  · simp only [hle, ↓reduceIte] at hmain
    rw [hmain]; grind

/-- Phase 1 不要な初期タブローの目的関数値は `senseSign * objVal prob v` に一致する -/
theorem buildInitialSetup_noart_obj {prob : LPProblem}
    (hnoart : (buildInitialSetup prob).hasArtificial = false)
    {v : Nat → Rat} (hsat : SatisfiesTableau (buildInitialSetup prob).tableau v) :
    tableauObjVal (buildInitialSetup prob).tableau v = senseSign prob.sense * objVal prob v := by
  let setup := buildInitialSetup prob
  let n := prob.objective.size
  let rawObj : Array Rat := Array.ofFn fun (j : Fin (setup.tableau.numVars + 1)) =>
    if j.val < n then -(senseSign prob.sense * prob.objective.getD j.val 0) else 0
  have hinv := priceObjAux_obj_invariant
    (rows := setup.tableau.constraints) (basis := setup.tableau.basis)
    (rawObj := rawObj) (numVars := setup.tableau.numVars) (k := setup.tableau.constraints.size)
    (Nat.le_refl _) (by simp [rawObj]) hsat
  have htab_obj : tableauObjVal setup.tableau v =
      rawObj.getD setup.tableau.numVars 0 - dot rawObj v setup.tableau.numVars := by
    unfold tableauObjVal
    have heq : setup.tableau.objRow =
        priceObjAux setup.tableau.constraints setup.tableau.basis rawObj setup.tableau.constraints.size := by
      dsimp only [setup, buildInitialSetup, priceObj]
      congr 1
      have hflag : ¬ (countArtBefore (prob.constraints.map (normalizeConstraint prob.objective.size))
          (prob.constraints.map (normalizeConstraint prob.objective.size)).size > 0) :=
        of_decide_eq_false hnoart
      simp only [hflag, ↓reduceIte]
      rfl
    rw [heq]; exact hinv
  change tableauObjVal setup.tableau v = _
  rw [htab_obj]
  have hn_le : n ≤ setup.tableau.numVars := by
    have ⟨_, _, h1, h2, _⟩ := buildInitialSetup_valid prob
    exact Nat.le_trans h1 h2
  have hrhs0 : rawObj.getD setup.tableau.numVars 0 = 0 := by
    dsimp only [rawObj]
    rw [getD_ofFn _ setup.tableau.numVars 0 (Nat.lt_succ_self _)]
    have hnot : ¬ (setup.tableau.numVars < n) := by omega
    simp only [hnot, ↓reduceIte]
  rw [hrhs0]
  have hdot_raw : dot rawObj v setup.tableau.numVars = -(senseSign prob.sense * objVal prob v) := by
    unfold objVal
    suffices ∀ k ≤ setup.tableau.numVars,
        dot rawObj v k = -(senseSign prob.sense * dot prob.objective v (min k n)) by
      have h := this setup.tableau.numVars (Nat.le_refl _)
      have hmin : min setup.tableau.numVars n = n := by omega
      rw [hmin] at h
      exact h
    intro k hk
    induction k with
    | zero => simp [dot]
    | succ m ihm =>
      simp only [dot]
      rw [ihm (by omega)]
      dsimp only [rawObj]
      rw [getD_ofFn _ m 0 (by omega)]
      by_cases hmlt : m < n
      · simp only [hmlt, ↓reduceIte]
        have hmin1 : min m n = m := by omega
        have hmin2 : min (m + 1) n = m + 1 := by omega
        rw [hmin1, hmin2]; simp only [dot]; grind
      · simp only [hmlt, ↓reduceIte]
        have hmin1 : min m n = n := by omega
        have hmin2 : min (m + 1) n = n := by omega
        rw [hmin1, hmin2]; grind
  rw [hdot_raw]; grind

/-! ## 10. エンドツーエンド健全性定理（最適性・非有界性・実行不能性） -/

/-- `extractSolution` の展開用補助定理 -/
private theorem extractSolution_sound {prob : LPProblem} {optTab : Tableau} {sol : Array Rat} {val : Rat}
    (hv_opt : ValidTableau optTab)
    (hext : extractSolution optTab prob.objective.size prob.sense = .optimal sol val)
    (hfeas_sol : Feasible prob (basicSolution optTab))
    (hobj_sol : tableauObjVal optTab (basicSolution optTab) =
      senseSign prob.sense * objVal prob (basicSolution optTab))
    (hbound : ∀ y : Nat → Rat, Feasible prob y →
      senseSign prob.sense * objVal prob y ≤ optTab.objRow.getD optTab.numVars 0) :
    sol.size = prob.objective.size ∧
    objVal prob (fun j => sol.getD j 0) = val ∧
    IsOptimal prob (fun j => sol.getD j 0) := by
  unfold extractSolution at hext
  injection hext with hsol_eq hval_eq
  have hsol_size : sol.size = prob.objective.size := by
    rw [← hsol_eq]; simp
  have hsol_at : ∀ j < prob.objective.size, sol.getD j 0 = basicSolution optTab j := by
    intro j hj
    rw [← hsol_eq, getD_ofFn _ j 0 hj]
  have hobj_eq : objVal prob (fun j => sol.getD j 0) = objVal prob (basicSolution optTab) :=
    dot_congr (fun _ _ => rfl) (fun j hj => hsol_at j hj)
  have hfeas_eq : Feasible prob (fun j => sol.getD j 0) := by
    refine ⟨fun j hj => by dsimp only; rw [hsol_at j hj]; exact hfeas_sol.1 j hj, ?_⟩
    intro i hi
    have hdot_c : dot prob.constraints[i].coeffs (fun j => sol.getD j 0) prob.objective.size =
        dot prob.constraints[i].coeffs (basicSolution optTab) prob.objective.size :=
      dot_congr (fun _ _ => rfl) (fun j hj => hsol_at j hj)
    have hs := hfeas_sol.2 i hi
    cases hrel : prob.constraints[i].rel <;>
      simp only [satisfiesConstraint, hrel] at hs ⊢ <;>
      rw [hdot_c] <;> exact hs
  have hraw : optTab.objRow.getD optTab.numVars 0 =
      senseSign prob.sense * objVal prob (basicSolution optTab) := by
    rw [← basicSolution_objVal hv_opt, hobj_sol]
  have hval_match : objVal prob (fun j => sol.getD j 0) = val := by
    rw [hobj_eq, ← hval_eq, hraw]
    cases prob.sense <;> simp only [senseSign] <;> grind
  refine ⟨hsol_size, hval_match, hfeas_eq, ?_⟩
  intro y hy
  have hby := hbound y hy
  rw [hraw, ← hobj_eq] at hby
  cases hs : prob.sense with
  | maximize =>
    simp only [senseSign, hs] at hby ⊢
    rw [Rat.one_mul, Rat.one_mul] at hby
    exact hby
  | minimize =>
    simp only [senseSign, hs] at hby ⊢
    have h1 : (-1 : Rat) * objVal prob y = -objVal prob y := by grind
    have h2 : (-1 : Rat) * objVal prob (fun j => sol.getD j 0) =
        -objVal prob (fun j => sol.getD j 0) := by grind
    rw [h1, h2] at hby
    have := rat_neg_le_neg hby
    rw [Rat.neg_neg, Rat.neg_neg] at this
    exact this

/--
**定理 1（最適性の健全性 / Optimality Soundness）**:
`solve prob maxIter = .optimal sol val` ならば、
1. `sol` の長さは決定変数の個数 `prob.objective.size` に一致する。
2. `sol` における目的関数値は厳密に `val` である。
3. `sol` はすべての制約と非負条件を満たし、かつ任意の実行可能解に対して大域的に最適である。
-/
theorem solve_optimal_sound (prob : LPProblem) (maxIter : Nat)
    (sol : Array Rat) (val : Rat)
    (hsolve : solve prob maxIter = .optimal sol val) :
    sol.size = prob.objective.size ∧
    objVal prob (fun j => sol.getD j 0) = val ∧
    IsOptimal prob (fun j => sol.getD j 0) := by
  let setup := buildInitialSetup prob
  have hval_all := buildInitialSetup_valid prob
  change ValidTableau setup.tableau ∧
    setup.numDecisionVars = prob.objective.size ∧
    prob.objective.size ≤ setup.numRealVars ∧
    setup.numRealVars ≤ setup.tableau.numVars ∧
    (setup.hasArtificial = false → setup.tableau.numVars = setup.numRealVars) at hval_all
  rcases hval_all with ⟨hv_init, hndec, hn_le_real, hreal_le_tot, hnoart_eq⟩
  unfold solve at hsolve
  change ((if setup.hasArtificial then
      match simplexLoop setup.tableau maxIter with
      | .maxIterationsExceeded => SimplexResult.maxIterationsExceeded
      | .unbounded => SimplexResult.infeasible
      | .optimal p1Tab =>
        if p1Tab.objRow.getD p1Tab.numVars 0 < 0 then SimplexResult.infeasible
        else
          match simplexLoop (transitionToPhase2 p1Tab prob setup.numRealVars) maxIter with
          | .maxIterationsExceeded => SimplexResult.maxIterationsExceeded
          | .unbounded => SimplexResult.unbounded
          | .optimal p2Opt => extractSolution p2Opt setup.numDecisionVars prob.sense
    else
      match simplexLoop setup.tableau maxIter with
      | .maxIterationsExceeded => SimplexResult.maxIterationsExceeded
      | .unbounded => SimplexResult.unbounded
      | .optimal optTab => extractSolution optTab setup.numDecisionVars prob.sense) : SimplexResult) = .optimal sol val at hsolve
  cases hart : setup.hasArtificial with
  | true =>
    simp only [hart, ↓reduceIte] at hsolve
    cases hp1 : simplexLoop setup.tableau maxIter with
    | maxIterationsExceeded => rw [hp1] at hsolve; contradiction
    | unbounded => rw [hp1] at hsolve; contradiction
    | optimal p1Tab =>
      rw [hp1] at hsolve
      dsimp only at hsolve
      by_cases hneg : p1Tab.objRow.getD p1Tab.numVars 0 < 0
      · simp only [hneg, ↓reduceIte] at hsolve; contradiction
      · simp only [hneg, ↓reduceIte] at hsolve
        have hp1_ge0 : 0 ≤ p1Tab.objRow.getD p1Tab.numVars 0 := rat_le_of_not_lt hneg
        have ⟨hv_p1, hp1_nv, _, hp1_sat_iff, hp1_obj_eq⟩ := simplexLoop_optimal hv_init hp1
        -- Phase 1 最適値が 0 であることを証明（w ≤ 0 かつ w ≥ 0 より）
        have hp1_sol_sat : SatisfiesTableau setup.tableau (basicSolution p1Tab) :=
          (hp1_sat_iff _).mp (basicSolution_satisfies hv_p1)
        have hp1_val_eq : p1Tab.objRow.getD p1Tab.numVars 0 =
            - sumRange (basicSolution p1Tab) setup.numRealVars
                (setup.tableau.numVars - setup.numRealVars) := by
          rw [← basicSolution_objVal hv_p1, hp1_obj_eq _ hp1_sol_sat]
          exact buildInitialSetup_phase1_obj hart hp1_sol_sat
        have hp1_sum_nn : 0 ≤ sumRange (basicSolution p1Tab) setup.numRealVars
            (setup.tableau.numVars - setup.numRealVars) :=
          sumRange_nonneg (fun j _ _ => basicSolution_nonneg hv_p1 j)
        have hp1_sum_eq0 : sumRange (basicSolution p1Tab) setup.numRealVars
            (setup.tableau.numVars - setup.numRealVars) = 0 := by
          have hle0 : sumRange (basicSolution p1Tab) setup.numRealVars
              (setup.tableau.numVars - setup.numRealVars) ≤ 0 := by
            rw [hp1_val_eq] at hp1_ge0
            have := rat_neg_le_neg hp1_ge0
            rw [Rat.neg_neg] at this
            have hz : -(0 : Rat) = 0 := by decide
            rw [hz] at this
            exact this
          exact rat_le_antisymm hle0 hp1_sum_nn
        have hp1_art_zero : ∀ j, setup.numRealVars ≤ j → j < setup.tableau.numVars →
            basicSolution p1Tab j = 0 := by
          have := eq_zero_of_sumRange_eq_zero
            (fun j _ _ => basicSolution_nonneg hv_p1 j) hp1_sum_eq0
          intro j hj1 hj2
          exact this j hj1 (by omega)
        have hart_rhs0 : ∀ i < p1Tab.constraints.size, setup.numRealVars ≤ p1Tab.basis.getD i 0 →
            (p1Tab.constraints.getD i #[]).getD p1Tab.numVars 0 = 0 := by
          intro i hi hbi_art
          rw [← basicSolution_at_basis hv_p1.wf hv_p1.canon hi]
          have hbi_lt : p1Tab.basis.getD i 0 < setup.tableau.numVars := by
            rw [← hp1_nv]
            exact hv_p1.wf.basis_lt i (by rw [hv_p1.wf.basis_size]; exact hi)
          exact hp1_art_zero _ hbi_art hbi_lt
        -- Phase 1 → Phase 2 の移行
        have ⟨hv_cl, hcl_nv, hcl_real, hcl_sat_iff⟩ :=
          eliminateArtificials_sound hv_p1 (by omega)
            (countArtInBasis_le_size p1Tab.basis setup.numRealVars) hart_rhs0
        have ⟨hv_p2, hp2_nv, hp2_sat_iff, hp2_obj_eq⟩ :=
          buildPhase2Tableau_sound hv_cl (by omega) hn_le_real hcl_real
        -- Phase 2 の実行
        cases hp2 : simplexLoop (transitionToPhase2 p1Tab prob setup.numRealVars) maxIter with
        | maxIterationsExceeded => rw [hp2] at hsolve; contradiction
        | unbounded => rw [hp2] at hsolve; contradiction
        | optimal p2Opt =>
          rw [hp2] at hsolve
          dsimp only at hsolve
          rw [hndec] at hsolve
          have ⟨hv_opt, hopt_nv, hopt_end, hopt_sat_iff, hopt_obj_eq⟩ :=
            simplexLoop_optimal hv_p2 hp2
          -- 最適解 `basicSolution p2Opt` を人為変数 0 で拡張した割り当てで元の実行可能性を検証
          let xStar : Nat → Rat := fun j =>
            if j < setup.numRealVars then basicSolution p2Opt j else 0
          have hxStar_eq_real : ∀ j < setup.numRealVars, xStar j = basicSolution p2Opt j := by
            intro j hj; simp [xStar, hj]
          have hxStar_art0 : ∀ j, setup.numRealVars ≤ j → j < setup.tableau.numVars → xStar j = 0 := by
            intro j hj1 _; have hnot : ¬ (j < setup.numRealVars) := by omega
            dsimp only [xStar]; simp only [hnot, ↓reduceIte]
          have hxStar_sat_p2 : SatisfiesTableau (transitionToPhase2 p1Tab prob setup.numRealVars) xStar := by
            have hsat_p2 := (hopt_sat_iff (basicSolution p2Opt)).mp (basicSolution_satisfies hv_opt)
            intro i hi
            have h := hsat_p2 i hi
            rw [dot_congr (fun _ _ => rfl) (fun j hj => hxStar_eq_real j (by rw [← hp2_nv]; exact hj))]
            exact h
          have hxStar_sat_init : SatisfiesTableau setup.tableau xStar := by
            have h1 := (hp2_sat_iff xStar (by intro j a b; exact hxStar_art0 j a (by omega))).mp hxStar_sat_p2
            have h2 := (hcl_sat_iff xStar (by intro j a b; exact hxStar_art0 j a (by omega))).mp h1
            exact (hp1_sat_iff xStar).mp h2
          have hxStar_feas : Feasible prob xStar :=
            buildInitialSetup_project_feasible
              (fun j hj => by rw [hxStar_eq_real j hj]; exact basicSolution_nonneg hv_opt j)
              hxStar_art0 hxStar_sat_init
          have hsol_feas : Feasible prob (basicSolution p2Opt) := by
            refine ⟨fun j hj => basicSolution_nonneg hv_opt j, ?_⟩
            intro i hi
            have hdot_eq : dot prob.constraints[i].coeffs (basicSolution p2Opt) prob.objective.size =
                dot prob.constraints[i].coeffs xStar prob.objective.size :=
              dot_congr (fun _ _ => rfl) (fun j hj => (hxStar_eq_real j (by omega)).symm)
            have hs := hxStar_feas.2 i hi
            cases hrel : prob.constraints[i].rel <;>
              simp only [satisfiesConstraint, hrel] at hs ⊢ <;>
              rw [hdot_eq] <;> exact hs
          have hsol_obj : tableauObjVal p2Opt (basicSolution p2Opt) =
              senseSign prob.sense * objVal prob (basicSolution p2Opt) := by
            have hsat_p2 := (hopt_sat_iff (basicSolution p2Opt)).mp (basicSolution_satisfies hv_opt)
            rw [hopt_obj_eq _ hsat_p2, hp2_obj_eq _ hsat_p2]
          apply extractSolution_sound hv_opt hsolve hsol_feas hsol_obj
          intro y hy
          have ⟨vy, hvy_nn, hvy_art0, hvy_dec, hvy_sat_init⟩ :=
            buildInitialSetup_extend_feasible hy
          change ∀ j < setup.tableau.numVars, 0 ≤ vy j at hvy_nn
          change ∀ j, setup.numRealVars ≤ j → j < setup.tableau.numVars → vy j = 0 at hvy_art0
          have hvy_sat_p1 : SatisfiesTableau p1Tab vy := (hp1_sat_iff vy).mpr hvy_sat_init
          have hvy_sat_cl : SatisfiesTableau (eliminateArtificials p1Tab setup.numRealVars p1Tab.basis.size) vy :=
            (hcl_sat_iff vy (by intro j a b; exact hvy_art0 j a (by omega))).mpr hvy_sat_p1
          have hvy_sat_p2 : SatisfiesTableau (transitionToPhase2 p1Tab prob setup.numRealVars) vy :=
            (hp2_sat_iff vy (by intro j a b; exact hvy_art0 j a (by omega))).mpr hvy_sat_cl
          have hvy_sat_opt : SatisfiesTableau p2Opt vy := (hopt_sat_iff vy).mpr hvy_sat_p2
          have hobj_y : objVal prob vy = objVal prob y :=
            dot_congr (fun _ _ => rfl) (fun j hj => hvy_dec j hj)
          have hval_vy : tableauObjVal p2Opt vy = senseSign prob.sense * objVal prob y := by
            rw [hopt_obj_eq vy hvy_sat_p2, hp2_obj_eq vy hvy_sat_p2, hobj_y]
          rw [← hval_vy]
          exact (tableau_optimal hv_opt hopt_end).2.2.2 vy
            (fun j hj => hvy_nn j (by omega)) hvy_sat_opt
  | false =>
    simp only [hart, Bool.false_eq_true, ↓reduceIte] at hsolve
    have hnv_eq : setup.tableau.numVars = setup.numRealVars := hnoart_eq hart
    cases hloop : simplexLoop setup.tableau maxIter with
    | maxIterationsExceeded => rw [hloop] at hsolve; contradiction
    | unbounded => rw [hloop] at hsolve; contradiction
    | optimal optTab =>
      rw [hloop] at hsolve
      dsimp only at hsolve
      rw [hndec] at hsolve
      have ⟨hv_opt, hopt_nv, hopt_end, hopt_sat_iff, hopt_obj_eq⟩ :=
        simplexLoop_optimal hv_init hloop
      have hsol_sat_init : SatisfiesTableau setup.tableau (basicSolution optTab) :=
        (hopt_sat_iff _).mp (basicSolution_satisfies hv_opt)
      have hsol_feas : Feasible prob (basicSolution optTab) :=
        buildInitialSetup_project_feasible
          (fun j _ => basicSolution_nonneg hv_opt j)
          (fun j hj1 hj2 => by
            change setup.numRealVars ≤ j at hj1
            change j < setup.tableau.numVars at hj2
            omega)
          hsol_sat_init
      have hsol_obj : tableauObjVal optTab (basicSolution optTab) =
          senseSign prob.sense * objVal prob (basicSolution optTab) := by
        rw [hopt_obj_eq _ hsol_sat_init]
        exact buildInitialSetup_noart_obj hart hsol_sat_init
      apply extractSolution_sound hv_opt hsolve hsol_feas hsol_obj
      intro y hy
      have ⟨vy, hvy_nn, _, hvy_dec, hvy_sat_init⟩ := buildInitialSetup_extend_feasible hy
      change ∀ j < setup.tableau.numVars, 0 ≤ vy j at hvy_nn
      have hvy_sat_opt : SatisfiesTableau optTab vy := (hopt_sat_iff vy).mpr hvy_sat_init
      have hobj_y : objVal prob vy = objVal prob y :=
        dot_congr (fun _ _ => rfl) (fun j hj => hvy_dec j hj)
      have hval_vy : tableauObjVal optTab vy = senseSign prob.sense * objVal prob y := by
        rw [hopt_obj_eq vy hvy_sat_init, buildInitialSetup_noart_obj hart hvy_sat_init, hobj_y]
      rw [← hval_vy]
      exact (tableau_optimal hv_opt hopt_end).2.2.2 vy
        (fun j hj => hvy_nn j (by omega)) hvy_sat_opt

/--
**定理 2（非有界性の健全性 / Unboundedness Soundness）**:
`solve prob maxIter = .unbounded` ならば、
最大化問題では任意の上界 `M` を超える実行可能解が、
最小化問題では任意の下界 `M` を下回る実行可能解が存在する。
-/
theorem solve_unbounded_sound (prob : LPProblem) (maxIter : Nat)
    (hsolve : solve prob maxIter = .unbounded) :
    IsUnbounded prob := by
  let setup := buildInitialSetup prob
  have hval_all := buildInitialSetup_valid prob
  change ValidTableau setup.tableau ∧
    setup.numDecisionVars = prob.objective.size ∧
    prob.objective.size ≤ setup.numRealVars ∧
    setup.numRealVars ≤ setup.tableau.numVars ∧
    (setup.hasArtificial = false → setup.tableau.numVars = setup.numRealVars) at hval_all
  rcases hval_all with ⟨hv_init, _, hn_le_real, hreal_le_tot, hnoart_eq⟩
  unfold solve at hsolve
  change ((if setup.hasArtificial then
      match simplexLoop setup.tableau maxIter with
      | .maxIterationsExceeded => SimplexResult.maxIterationsExceeded
      | .unbounded => SimplexResult.infeasible
      | .optimal p1Tab =>
        if p1Tab.objRow.getD p1Tab.numVars 0 < 0 then SimplexResult.infeasible
        else
          match simplexLoop (transitionToPhase2 p1Tab prob setup.numRealVars) maxIter with
          | .maxIterationsExceeded => SimplexResult.maxIterationsExceeded
          | .unbounded => SimplexResult.unbounded
          | .optimal p2Opt => extractSolution p2Opt setup.numDecisionVars prob.sense
    else
      match simplexLoop setup.tableau maxIter with
      | .maxIterationsExceeded => SimplexResult.maxIterationsExceeded
      | .unbounded => SimplexResult.unbounded
      | .optimal optTab => extractSolution optTab setup.numDecisionVars prob.sense) : SimplexResult) = .unbounded at hsolve
  cases hart : setup.hasArtificial with
  | true =>
    simp only [hart, ↓reduceIte] at hsolve
    cases hp1 : simplexLoop setup.tableau maxIter with
    | maxIterationsExceeded => rw [hp1] at hsolve; contradiction
    | unbounded => rw [hp1] at hsolve; contradiction
    | optimal p1Tab =>
      rw [hp1] at hsolve
      dsimp only at hsolve
      by_cases hneg : p1Tab.objRow.getD p1Tab.numVars 0 < 0
      · simp only [hneg, ↓reduceIte] at hsolve; contradiction
      · simp only [hneg, ↓reduceIte] at hsolve
        have hp1_ge0 : 0 ≤ p1Tab.objRow.getD p1Tab.numVars 0 := rat_le_of_not_lt hneg
        have ⟨hv_p1, hp1_nv, _, hp1_sat_iff, hp1_obj_eq⟩ := simplexLoop_optimal hv_init hp1
        have hp1_sol_sat : SatisfiesTableau setup.tableau (basicSolution p1Tab) :=
          (hp1_sat_iff _).mp (basicSolution_satisfies hv_p1)
        have hp1_val_eq : p1Tab.objRow.getD p1Tab.numVars 0 =
            - sumRange (basicSolution p1Tab) setup.numRealVars
                (setup.tableau.numVars - setup.numRealVars) := by
          rw [← basicSolution_objVal hv_p1, hp1_obj_eq _ hp1_sol_sat]
          exact buildInitialSetup_phase1_obj hart hp1_sol_sat
        have hp1_sum_nn : 0 ≤ sumRange (basicSolution p1Tab) setup.numRealVars
            (setup.tableau.numVars - setup.numRealVars) :=
          sumRange_nonneg (fun j _ _ => basicSolution_nonneg hv_p1 j)
        have hp1_sum_eq0 : sumRange (basicSolution p1Tab) setup.numRealVars
            (setup.tableau.numVars - setup.numRealVars) = 0 := by
          have hle0 : sumRange (basicSolution p1Tab) setup.numRealVars
              (setup.tableau.numVars - setup.numRealVars) ≤ 0 := by
            rw [hp1_val_eq] at hp1_ge0
            have := rat_neg_le_neg hp1_ge0
            rw [Rat.neg_neg] at this
            have hz : -(0 : Rat) = 0 := by decide
            rw [hz] at this
            exact this
          exact rat_le_antisymm hle0 hp1_sum_nn
        have hart_rhs0 : ∀ i < p1Tab.constraints.size, setup.numRealVars ≤ p1Tab.basis.getD i 0 →
            (p1Tab.constraints.getD i #[]).getD p1Tab.numVars 0 = 0 := by
          intro i hi hbi_art
          rw [← basicSolution_at_basis hv_p1.wf hv_p1.canon hi]
          have hbi_lt : p1Tab.basis.getD i 0 < setup.tableau.numVars := by
            rw [← hp1_nv]; exact hv_p1.wf.basis_lt i (by rw [hv_p1.wf.basis_size]; exact hi)
          exact eq_zero_of_sumRange_eq_zero
            (fun j _ _ => basicSolution_nonneg hv_p1 j) hp1_sum_eq0 _ hbi_art (by omega)
        have ⟨hv_cl, hcl_nv, hcl_real, hcl_sat_iff⟩ :=
          eliminateArtificials_sound hv_p1 (by omega)
            (countArtInBasis_le_size p1Tab.basis setup.numRealVars) hart_rhs0
        have ⟨hv_p2, hp2_nv, hp2_sat_iff, hp2_obj_eq⟩ :=
          buildPhase2Tableau_sound hv_cl (by omega) hn_le_real hcl_real
        cases hp2 : simplexLoop (transitionToPhase2 p1Tab prob setup.numRealVars) maxIter with
        | maxIterationsExceeded => rw [hp2] at hsolve; contradiction
        | optimal _ => rw [hp2] at hsolve; dsimp only at hsolve; unfold extractSolution at hsolve; contradiction
        | unbounded =>
          have hunb := simplexLoop_unbounded hv_p2 hp2
          intro M
          let target : Rat := match prob.sense with | .maximize => M | .minimize => -M
          have ⟨v, hv_nn, hv_sat_p2, hgt⟩ := hunb target
          let v0 : Nat → Rat := fun j => if j < setup.numRealVars then v j else 0
          have hv0_eq : ∀ j < setup.numRealVars, v0 j = v j := fun j hj => by simp [v0, hj]
          have hv0_art : ∀ j, setup.numRealVars ≤ j → j < setup.tableau.numVars → v0 j = 0 := by
            intro j hj1 _; have hnot : ¬ (j < setup.numRealVars) := by omega
            dsimp only [v0]; simp only [hnot, ↓reduceIte]
          have hv0_sat_p2 : SatisfiesTableau (transitionToPhase2 p1Tab prob setup.numRealVars) v0 := by
            intro i hi
            have h := hv_sat_p2 i hi
            rw [dot_congr (fun _ _ => rfl) (fun j hj => hv0_eq j (by rw [← hp2_nv]; exact hj))]
            exact h
          have hv0_sat_init : SatisfiesTableau setup.tableau v0 := by
            have h1 := (hp2_sat_iff v0 (by intro j a b; exact hv0_art j a (by omega))).mp hv0_sat_p2
            have h2 := (hcl_sat_iff v0 (by intro j a b; exact hv0_art j a (by omega))).mp h1
            exact (hp1_sat_iff v0).mp h2
          have hv0_feas : Feasible prob v0 :=
            buildInitialSetup_project_feasible
              (fun j hj => by rw [hv0_eq j hj]; exact hv_nn j (by rw [hp2_nv]; exact hj))
              hv0_art hv0_sat_init
          have hobj_v0 : objVal prob v0 = objVal prob v :=
            dot_congr (fun _ _ => rfl) (fun j hj => hv0_eq j (by omega))
          rw [hp2_obj_eq v hv_sat_p2, ← hobj_v0] at hgt
          refine ⟨v0, hv0_feas, ?_⟩
          cases hs : prob.sense with
          | maximize =>
            simp only [target, senseSign, hs, Rat.one_mul] at hgt ⊢
            exact hgt
          | minimize =>
            simp only [target, senseSign, hs] at hgt ⊢
            have hneg_eq : (-1 : Rat) * objVal prob v0 = -objVal prob v0 := by grind
            rw [hneg_eq] at hgt
            have := rat_neg_lt_neg hgt
            rw [Rat.neg_neg, Rat.neg_neg] at this
            exact this
  | false =>
    simp only [hart, Bool.false_eq_true, ↓reduceIte] at hsolve
    have hnv_eq : setup.tableau.numVars = setup.numRealVars := hnoart_eq hart
    cases hloop : simplexLoop setup.tableau maxIter with
    | maxIterationsExceeded => rw [hloop] at hsolve; contradiction
    | optimal _ => rw [hloop] at hsolve; dsimp only at hsolve; unfold extractSolution at hsolve; contradiction
    | unbounded =>
      have hunb := simplexLoop_unbounded hv_init hloop
      intro M
      let target : Rat := match prob.sense with | .maximize => M | .minimize => -M
      have ⟨v, hv_nn, hv_sat, hgt⟩ := hunb target
      have hv_feas : Feasible prob v :=
        buildInitialSetup_project_feasible
          (fun j hj => hv_nn j (by change j < setup.numRealVars at hj; omega))
          (fun j hj1 hj2 => by
            change setup.numRealVars ≤ j at hj1
            change j < setup.tableau.numVars at hj2
            omega)
          hv_sat
      rw [buildInitialSetup_noart_obj hart hv_sat] at hgt
      refine ⟨v, hv_feas, ?_⟩
      cases hs : prob.sense with
      | maximize =>
        simp only [target, senseSign, hs, Rat.one_mul] at hgt ⊢
        exact hgt
      | minimize =>
        simp only [target, senseSign, hs] at hgt ⊢
        have hneg_eq : (-1 : Rat) * objVal prob v = -objVal prob v := by grind
        rw [hneg_eq] at hgt
        have := rat_neg_lt_neg hgt
        rw [Rat.neg_neg, Rat.neg_neg] at this
        exact this

/--
**定理 3（実行不能性の健全性 / Infeasibility Soundness）**:
`solve prob maxIter = .infeasible` ならば、
元の問題 `prob` のすべての制約と非負条件を同時に満たす解 `x` は存在しない。
-/
theorem solve_infeasible_sound (prob : LPProblem) (maxIter : Nat)
    (hsolve : solve prob maxIter = .infeasible) :
    ∀ x : Nat → Rat, ¬ Feasible prob x := by
  let setup := buildInitialSetup prob
  have hval_all := buildInitialSetup_valid prob
  change ValidTableau setup.tableau ∧
    setup.numDecisionVars = prob.objective.size ∧
    prob.objective.size ≤ setup.numRealVars ∧
    setup.numRealVars ≤ setup.tableau.numVars ∧
    (setup.hasArtificial = false → setup.tableau.numVars = setup.numRealVars) at hval_all
  rcases hval_all with ⟨hv_init, _, _, hreal_le_tot, _⟩
  unfold solve at hsolve
  change ((if setup.hasArtificial then
      match simplexLoop setup.tableau maxIter with
      | .maxIterationsExceeded => SimplexResult.maxIterationsExceeded
      | .unbounded => SimplexResult.infeasible
      | .optimal p1Tab =>
        if p1Tab.objRow.getD p1Tab.numVars 0 < 0 then SimplexResult.infeasible
        else
          match simplexLoop (transitionToPhase2 p1Tab prob setup.numRealVars) maxIter with
          | .maxIterationsExceeded => SimplexResult.maxIterationsExceeded
          | .unbounded => SimplexResult.unbounded
          | .optimal p2Opt => extractSolution p2Opt setup.numDecisionVars prob.sense
    else
      match simplexLoop setup.tableau maxIter with
      | .maxIterationsExceeded => SimplexResult.maxIterationsExceeded
      | .unbounded => SimplexResult.unbounded
      | .optimal optTab => extractSolution optTab setup.numDecisionVars prob.sense) : SimplexResult) = .infeasible at hsolve
  cases hart : setup.hasArtificial with
  | false =>
    simp only [hart, Bool.false_eq_true, ↓reduceIte] at hsolve
    cases hloop : simplexLoop setup.tableau maxIter with
    | maxIterationsExceeded => rw [hloop] at hsolve; contradiction
    | unbounded => rw [hloop] at hsolve; contradiction
    | optimal _ =>
      rw [hloop] at hsolve; dsimp only at hsolve; unfold extractSolution at hsolve; contradiction
  | true =>
    simp only [hart, ↓reduceIte] at hsolve
    cases hp1 : simplexLoop setup.tableau maxIter with
    | maxIterationsExceeded => rw [hp1] at hsolve; contradiction
    | unbounded =>
      -- Phase 1 の目的関数 w = -∑ a_k は常に ≤ 0 なので非有界にはなり得ない（矛盾）
      exfalso
      have ⟨v, hv_nn, hv_sat, hgt⟩ := simplexLoop_unbounded hv_init hp1 0
      rw [buildInitialSetup_phase1_obj hart hv_sat] at hgt
      have hsum_nn : 0 ≤ sumRange v setup.numRealVars (setup.tableau.numVars - setup.numRealVars) :=
        sumRange_nonneg (fun j hj1 hj2 => hv_nn j (by omega))
      have hle0 : -sumRange v setup.numRealVars (setup.tableau.numVars - setup.numRealVars) ≤ 0 := by
        have := rat_neg_le_neg hsum_nn
        have hz : -(0 : Rat) = 0 := by decide
        rw [hz] at this
        exact this
      exact (Rat.not_le.mpr hgt) hle0
    | optimal p1Tab =>
      rw [hp1] at hsolve
      dsimp only at hsolve
      by_cases hneg : p1Tab.objRow.getD p1Tab.numVars 0 < 0
      · -- Phase 1 の最適値が負なので、実行可能解 x が存在すれば w = 0 ≤ p1ObjVal < 0 で矛盾
        intro x hx
        have ⟨hv_p1, hp1_nv, hp1_end, hp1_sat_iff, hp1_obj_eq⟩ := simplexLoop_optimal hv_init hp1
        have ⟨v, hv_nn, hv_art0, _, hv_sat_init⟩ := buildInitialSetup_extend_feasible hx
        change ∀ j < setup.tableau.numVars, 0 ≤ v j at hv_nn
        change ∀ j, setup.numRealVars ≤ j → j < setup.tableau.numVars → v j = 0 at hv_art0
        have hv_sat_p1 : SatisfiesTableau p1Tab v := (hp1_sat_iff v).mpr hv_sat_init
        have hle := (tableau_optimal hv_p1 hp1_end).2.2.2 v
          (fun j hj => hv_nn j (by omega)) hv_sat_p1
        rw [hp1_obj_eq v hv_sat_init, buildInitialSetup_phase1_obj hart hv_sat_init] at hle
        have hsum0 : sumRange v setup.numRealVars (setup.tableau.numVars - setup.numRealVars) = 0 :=
          sumRange_eq_zero_of_zero (fun j hj1 hj2 => hv_art0 j hj1 (by omega))
        rw [hsum0] at hle
        have hz : -(0 : Rat) = 0 := by decide
        rw [hz] at hle
        exact (Rat.not_le.mpr hneg) hle
      · simp only [hneg, ↓reduceIte] at hsolve
        cases hp2 : simplexLoop (transitionToPhase2 p1Tab prob setup.numRealVars) maxIter with
        | maxIterationsExceeded => rw [hp2] at hsolve; contradiction
        | unbounded => rw [hp2] at hsolve; contradiction
        | optimal _ =>
          rw [hp2] at hsolve; dsimp only at hsolve; unfold extractSolution at hsolve; contradiction

end Simplex
