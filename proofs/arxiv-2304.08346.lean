import OMAStatements.S_arxiv_2304_08346

namespace OMA.X_arxiv_2304_08346

open Finset

def moment {n : ℕ} (r : ℕ) (x : Fin n → ℝ) : ℝ := ∑ i, x i ^ r

def diffSq {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) : ℝ := (x i - x j) ^ 2

lemma diffSq_nonneg {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) : 0 ≤ diffSq x i j :=
  sq_nonneg _

lemma diffSq_symm {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) : diffSq x i j = diffSq x j i := by
  unfold diffSq
  ring

lemma diffSq_zero {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) : diffSq x i j = 0 ↔ x i = x j := by
  simp [diffSq, sub_eq_zero]

def outside {n : ℕ} (i j : Fin n) : Finset (Fin n) := (univ.erase i).erase j

lemma mem_outside {n : ℕ} {i j k : Fin n} : k ∈ outside i j ↔ k ≠ i ∧ k ≠ j := by
  simp [outside, and_comm]

def weightedRow {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, diffSq x i j

def totalWeight {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, weightedRow x i

def disjointWeight {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k ∈ outside i j, ∑ l ∈ outside i j, diffSq x i j * diffSq x k l

lemma sum_outside {n : ℕ} (f : Fin n → ℝ) {i j : Fin n} (h : i ≠ j) :
    ∑ k ∈ outside i j, f k = (∑ k, f k) - f i - f j := by
  have h₁ := sum_erase_add univ f (mem_univ i)
  have h₂ := sum_erase_add (univ.erase i) f (mem_erase.mpr ⟨h.symm, mem_univ j⟩)
  unfold outside
  linarith

lemma remaining_weight {n : ℕ} (x : Fin n → ℝ) {i j : Fin n} (h : i ≠ j) :
    ∑ k ∈ outside i j, ∑ l ∈ outside i j, diffSq x k l =
      totalWeight x - 2 * weightedRow x i - 2 * weightedRow x j + 2 * diffSq x i j := by
  have hs (k : Fin n) : ∑ l ∈ outside i j, diffSq x k l =
      weightedRow x k - diffSq x k i - diffSq x k j := sum_outside _ h
  simp_rw [hs]
  rw [sum_sub_distrib, sum_sub_distrib, sum_outside (weightedRow x) h,
    sum_outside (fun k => diffSq x k i) h, sum_outside (fun k => diffSq x k j) h]
  have hcol (v : Fin n) : ∑ k, diffSq x k v = weightedRow x v :=
    sum_congr rfl (fun k _ => diffSq_symm x k v)
  rw [hcol i, hcol j, diffSq_symm x j i]
  simp [diffSq, totalWeight]
  ring

lemma weighted_identity {n : ℕ} (x : Fin n → ℝ) :
    disjointWeight x = (totalWeight x) ^ 2 - 4 * ∑ i, (weightedRow x i) ^ 2
      + 2 * ∑ i, ∑ j, (diffSq x i j) ^ 2 := by
  have ht (i j : Fin n) :
      ∑ k ∈ outside i j, ∑ l ∈ outside i j, diffSq x i j * diffSq x k l =
        diffSq x i j * totalWeight x - 2 * (diffSq x i j * weightedRow x i) -
          2 * (diffSq x i j * weightedRow x j) + 2 * (diffSq x i j) ^ 2 := by
    simp_rw [← mul_sum]
    by_cases h : i = j
    · subst j
      simp [diffSq]
    · rw [remaining_weight _ h]
      ring
  have hr (i : Fin n) : ∑ j, diffSq x i j = weightedRow x i := rfl
  have hc (j : Fin n) : ∑ i, diffSq x i j = weightedRow x j :=
    sum_congr rfl (fun i _ => diffSq_symm x i j)
  have hx : ∑ i, ∑ j, diffSq x i j * weightedRow x j = ∑ j, (weightedRow x j) ^ 2 := by
    rw [sum_comm]
    simp only [← sum_mul, hc, pow_two]
  simp_rw [disjointWeight, ht, sum_add_distrib, sum_sub_distrib]
  simp only [← mul_sum]
  rw [hx]
  simp only [← sum_mul, hr, pow_two]
  unfold totalWeight
  ring

lemma row_formula {n : ℕ} (x : Fin n → ℝ) (h : ∑ i, x i = 0) (i : Fin n) :
    weightedRow x i = (n : ℝ) * x i ^ 2 + moment 2 x := by
  simp only [weightedRow, diffSq, sub_sq, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, h, mul_zero, sub_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, moment]

lemma total_formula {n : ℕ} (x : Fin n → ℝ) (h : ∑ i, x i = 0) :
    totalWeight x = 2 * (n : ℝ) * moment 2 x := by
  simp only [totalWeight, row_formula x h, sum_add_distrib, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (n : ℝ) * moment 2 x + n * moment 2 x = _
  ring

lemma row_square_sum {n : ℕ} (x : Fin n → ℝ) (h : ∑ i, x i = 0) :
    ∑ i, (weightedRow x i) ^ 2 = (n : ℝ) ^ 2 * moment 4 x + 3 * n * (moment 2 x) ^ 2 := by
  have he (i : Fin n) : ((n : ℝ) * x i ^ 2 + moment 2 x) ^ 2 =
      (n : ℝ) ^ 2 * x i ^ 4 + (2 * n * moment 2 x) * x i ^ 2 + (moment 2 x) ^ 2 := by ring
  simp only [row_formula x h, he, sum_add_distrib, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (n : ℝ) ^ 2 * moment 4 x + (2 * n * moment 2 x) * moment 2 x +
    n * (moment 2 x) ^ 2 = _
  ring

lemma diff_fourth_sum {n : ℕ} (x : Fin n → ℝ) (h : ∑ i, x i = 0) :
    ∑ i, ∑ j, (diffSq x i j) ^ 2 = 2 * n * moment 4 x + 6 * (moment 2 x) ^ 2 := by
  have hp (i j : Fin n) : (diffSq x i j) ^ 2 =
      x i ^ 4 - (4 * x i ^ 3) * x j + (6 * x i ^ 2) * x j ^ 2 -
        (4 * x i) * x j ^ 3 + x j ^ 4 := by unfold diffSq; ring
  have hr (i : Fin n) : ∑ j, (diffSq x i j) ^ 2 =
      n * x i ^ 4 + (6 * moment 2 x) * x i ^ 2 -
        (4 * moment 3 x) * x i + moment 4 x := by
    simp only [hp, sum_add_distrib, sum_sub_distrib, ← mul_sum, h, mul_zero,
      sub_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold moment
    ring
  simp only [hr, sum_add_distrib, sum_sub_distrib, ← mul_sum, h, mul_zero,
    sub_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold moment
  ring

lemma disjoint_identity {n : ℕ} (x : Fin n → ℝ) (h : ∑ i, x i = 0) :
    disjointWeight x = 4 * (((n : ℝ) ^ 2 - 3 * n + 3) * (moment 2 x) ^ 2 -
      (n : ℝ) * ((n : ℝ) - 1) * moment 4 x) := by
  rw [weighted_identity, total_formula x h, row_square_sum x h, diff_fourth_sum x h]
  ring

lemma disjoint_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ disjointWeight x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (diffSq_nonneg _ _ _) (diffSq_nonneg _ _ _)

lemma disjoint_pairs {n : ℕ} (x : Fin n → ℝ) :
    disjointWeight x = 0 ↔ ∀ i j k l : Fin n, k ∈ outside i j → l ∈ outside i j →
      x i = x j ∨ x k = x l := by
  constructor
  · intro h i j k l hk hl
    have h0 := sum_eq_zero_iff_of_nonneg (s := univ) (f := fun i : Fin n =>
      ∑ j, ∑ k ∈ outside i j, ∑ l ∈ outside i j, diffSq x i j * diffSq x k l)
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg (diffSq_nonneg _ _ _) (diffSq_nonneg _ _ _))
    have hi := h0.mp h i (mem_univ _)
    have hj := (sum_eq_zero_iff_of_nonneg (s := univ) (fun _ _ =>
      sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg (diffSq_nonneg _ _ _) (diffSq_nonneg _ _ _))).mp hi j (mem_univ _)
    have hk' := (sum_eq_zero_iff_of_nonneg (s := outside i j) (fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (diffSq_nonneg _ _ _) (diffSq_nonneg _ _ _))).mp hj k hk
    have hl' := (sum_eq_zero_iff_of_nonneg (s := outside i j) (fun _ _ =>
      mul_nonneg (diffSq_nonneg _ _ _) (diffSq_nonneg _ _ _))).mp hk' l hl
    simpa only [mul_eq_zero, diffSq_zero] using hl'
  · intro h
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    apply sum_eq_zero
    intro k hk
    apply sum_eq_zero
    intro l hl
    exact mul_eq_zero.mpr ((h i j k l hk hl).imp (fun e => (diffSq_zero _ _ _).2 e)
      (fun e => (diffSq_zero _ _ _).2 e))

def outlier {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∃ i : Fin n, ∃ c : ℝ, ∀ j : Fin n, j ≠ i → x j = c

lemma outlier_disjoint {n : ℕ} (x : Fin n → ℝ) (h : outlier x) :
    ∀ i j k l : Fin n, k ∈ outside i j → l ∈ outside i j → x i = x j ∨ x k = x l := by
  obtain ⟨a, c, h⟩ := h
  intro i j k l hk hl
  rw [mem_outside] at hk hl
  by_cases hi : i = a
  · subst i
    exact Or.inr ((h k hk.1).trans (h l hl.1).symm)
  by_cases hj : j = a
  · subst j
    exact Or.inr ((h k hk.2).trans (h l hl.2).symm)
  exact Or.inl ((h i hi).trans (h j hj).symm)

lemma disjoint_outlier {n : ℕ} (hn : 4 ≤ n) (x : Fin n → ℝ)
    (h : ∀ i j k l : Fin n, k ∈ outside i j → l ∈ outside i j → x i = x j ∨ x k = x l) :
    outlier x := by
  by_cases hx : ∃ i j, x i ≠ x j
  · obtain ⟨i, j, hij⟩ := hx
    have hne : i ≠ j := fun e => hij (congrArg x e)
    have hcard : (outside i j).card = n - 1 - 1 := by
      rw [outside, card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_univ j⟩),
        card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    obtain ⟨a, b, ha, hb, hab⟩ := one_lt_card_iff.mp (by rw [hcard]; omega : 1 < (outside i j).card)
    have ha' := mem_outside.mp ha
    have hb' := mem_outside.mp hb
    have hab' : x a = x b := (h i j a b ha hb).resolve_left hij
    have hi_or_hj := h i a j b (mem_outside.mpr ⟨hne.symm, ha'.2.symm⟩)
      (mem_outside.mpr ⟨hb'.1, hab.symm⟩)
    rcases hi_or_hj with hi | hj
    · refine ⟨j, x a, fun k hk => ?_⟩
      by_cases hki : k = i
      · simpa [hki] using hi
      exact (h i j k a (mem_outside.mpr ⟨hki, hk⟩) ha).resolve_left hij
    · refine ⟨i, x a, fun k hk => ?_⟩
      by_cases hkj : k = j
      · simpa [hkj] using hj.trans hab'.symm
      exact (h i j k a (mem_outside.mpr ⟨hk, hkj⟩) ha).resolve_left hij
  · let i : Fin n := ⟨0, by omega⟩
    refine ⟨i, x i, fun j _ => ?_⟩
    by_contra hj
    exact hx ⟨j, i, hj⟩

lemma disjoint_zero_iff {n : ℕ} (hn : 4 ≤ n) (x : Fin n → ℝ) :
    disjointWeight x = 0 ↔ outlier x :=
  (disjoint_pairs x).trans ⟨disjoint_outlier hn x, outlier_disjoint x⟩

def triangleWeight {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, diffSq x i j * diffSq x j k * diffSq x k i

lemma triangle_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ triangleWeight x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (diffSq_nonneg _ _ _) (diffSq_nonneg _ _ _)) (diffSq_nonneg _ _ _)

lemma triangle_outlier_zero {n : ℕ} (x : Fin n → ℝ) (ho : outlier x) :
    triangleWeight x = 0 := by
  obtain ⟨a, c, h⟩ := ho
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  apply sum_eq_zero
  intro k _
  by_cases hi : i = a <;> by_cases hj : j = a <;> by_cases hk : k = a
  all_goals
    have he : x i = x j ∨ x j = x k ∨ x k = x i := by
      first
      | exact Or.inl (congrArg x (hi.trans hj.symm))
      | exact Or.inr (Or.inl (congrArg x (hj.trans hk.symm)))
      | exact Or.inr (Or.inr (congrArg x (hk.trans hi.symm)))
      | exact Or.inl ((h i hi).trans (h j hj).symm)
      | exact Or.inr (Or.inl ((h j hj).trans (h k hk).symm))
      | exact Or.inr (Or.inr ((h k hk).trans (h i hi).symm))
    rcases he with he | he | he
    · rw [(diffSq_zero x i j).mpr he, zero_mul, zero_mul]
    · rw [(diffSq_zero x j k).mpr he, mul_zero, zero_mul]
    · rw [(diffSq_zero x k i).mpr he, mul_zero]

lemma three_triangle_zero (x : Fin 3 → ℝ) :
    triangleWeight x = 0 ↔ outlier x := by
  refine ⟨?_, triangle_outlier_zero x⟩
  intro h
  by_cases h01 : x 0 = x 1
  · refine ⟨2, x 0, fun j hj => ?_⟩
    fin_cases j <;> simp_all
  by_cases h12 : x 1 = x 2
  · refine ⟨0, x 1, fun j hj => ?_⟩
    fin_cases j <;> simp_all
  by_cases h20 : x 2 = x 0
  · refine ⟨1, x 0, fun j hj => ?_⟩
    fin_cases j <;> simp_all
  exfalso
  have he (i j : Fin 3) (h : x i ≠ x j) : 0 < diffSq x i j :=
    lt_of_le_of_ne (diffSq_nonneg x i j) (Ne.symm (diffSq_zero x i j |>.not.mpr h))
  have hpos := mul_pos (mul_pos (he 0 1 h01) (he 1 2 h12)) (he 2 0 h20)
  have hle : diffSq x 0 1 * diffSq x 1 2 * diffSq x 2 0 ≤ triangleWeight x :=
    (single_le_sum (fun k _ =>
      mul_nonneg (mul_nonneg (diffSq_nonneg x 0 1) (diffSq_nonneg x 1 k))
        (diffSq_nonneg x k 0)) (mem_univ 2)).trans
      ((single_le_sum (fun j _ => sum_nonneg fun k _ =>
        mul_nonneg (mul_nonneg (diffSq_nonneg x 0 j) (diffSq_nonneg x j k))
          (diffSq_nonneg x k 0)) (mem_univ 1)).trans
        (single_le_sum (fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ =>
          mul_nonneg (mul_nonneg (diffSq_nonneg x i j) (diffSq_nonneg x j k))
            (diffSq_nonneg x k i)) (mem_univ 0)))
  linarith

end OMA.X_arxiv_2304_08346

open OMA.X_arxiv_2304_08346 OMA.S_arxiv_2304_08346

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_08346.main := by
  intro n hn x hs
  by_cases h₃ : n = 3
  · subst n
    have hz : invariant x = -triangleWeight x := by rfl
    change invariant x ≤ 0 ∧ (invariant x = 0 ↔ outlier x)
    rw [hz]
    exact ⟨neg_nonpos.mpr (triangle_nonneg x), (neg_eq_zero.trans (three_triangle_zero x))⟩
  · have hn₄ : 4 ≤ n := by omega
    have hd : 0 < (n : ℝ) * ((n : ℝ) - 1) := by
      have h : (4 : ℝ) ≤ n := by exact_mod_cast hn₄
      exact mul_pos (by linarith) (by linarith)
    have he : invariant x =
        moment 4 x - (((n : ℝ)^2 - 3*n + 3) * (moment 2 x)^2) / ((n : ℝ)*((n : ℝ)-1)) := by
      simp only [invariant, if_neg h₃, moment]
      ring
    rw [he]
    change _ ≤ 0 ∧ (_ = 0 ↔ outlier x)
    have hid := disjoint_identity x hs
    refine ⟨sub_nonpos.mpr ((le_div_iff₀ hd).mpr ?_), ?_⟩
    · have hp := disjoint_nonneg x
      linarith
    · rw [← disjoint_zero_iff hn₄ x, sub_eq_zero, eq_div_iff hd.ne']
      constructor <;> intro hh <;> linarith
