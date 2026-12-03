import OMAStatements.S_mo_355416
import Mathlib

-- Credit: @Oceanswave

/-!
Using the two-coordinate Hamming scheme on `I = Fin (n + 1) × Fin (n + 1)` embedded into
`ℓ¹(Fin (n + 1) ⊕ Fin (n + 1))` via `p (a, b) = e_{inl a} + e_{inr b}`, the quasi-Gram matrix
satisfies `gram p x y = -4 + 6 δ_{x.1, y.1} + 6 δ_{x.2, y.2} - 4 δ_{x, y}`. Every function
`v : I → ℝ` with zero row and column sums is therefore an eigenvector of eigenvalue `-4 < 0`.
These form a linearly independent family of size `n²` (indexed by `Fin n × Fin n`), giving a
fraction `n² / (n + 1)² > 1 - ε` of negative eigenvalues for `n > 2 / ε`.
-/

open OMA.S_mo_355416

private def hammingPt (n : ℕ) (x : Fin (n + 1) × Fin (n + 1)) :
    Fin (n + 1) ⊕ Fin (n + 1) → ℝ
  | Sum.inl i => if i = x.1 then 1 else 0
  | Sum.inr j => if j = x.2 then 1 else 0

private def eigvec (n : ℕ) (j : Fin n × Fin n) (x : Fin (n + 1) × Fin (n + 1)) : ℝ :=
  ((if x.1 = j.1.succ then (1 : ℝ) else 0) - (if x.1 = 0 then 1 else 0)) *
  ((if x.2 = j.2.succ then (1 : ℝ) else 0) - (if x.2 = 0 then 1 else 0))

private lemma hammingPt_injective (n : ℕ) : Function.Injective (hammingPt n) := by
  intro x y h
  have h1 : x.1 = y.1 := by
    have hval := congrFun h (Sum.inl x.1)
    change (if x.1 = x.1 then (1 : ℝ) else 0) = if x.1 = y.1 then 1 else 0 at hval
    rw [if_pos rfl] at hval
    by_contra hne
    rw [if_neg hne] at hval
    norm_num at hval
  have h2 : x.2 = y.2 := by
    have hval := congrFun h (Sum.inr x.2)
    change (if x.2 = x.2 then (1 : ℝ) else 0) = if x.2 = y.2 then 1 else 0 at hval
    rw [if_pos rfl] at hval
    by_contra hne
    rw [if_neg hne] at hval
    norm_num at hval
  exact Prod.ext h1 h2

private lemma sum_abs_indicator {n : ℕ} (a : Fin (n + 1)) :
    ∑ i : Fin (n + 1), |if i = a then (1 : ℝ) else 0| = 1 := by
  have h : ∀ i : Fin (n + 1), |if i = a then (1 : ℝ) else 0| = if i = a then 1 else 0 := by
    intro i
    by_cases hi : i = a
    · rw [if_pos hi, abs_one]
    · rw [if_neg hi, abs_zero]
  simp_rw [h]
  exact Fintype.sum_ite_eq' a (fun _ => (1 : ℝ))

private lemma sum_abs_sub_indicator {n : ℕ} (a b : Fin (n + 1)) :
    ∑ i : Fin (n + 1), |(if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)| =
      if a = b then 0 else 2 := by
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    simp only [sub_self, abs_zero, Finset.sum_const_zero]
  · rw [if_neg hab]
    have h : ∀ i : Fin (n + 1),
        |(if i = a then (1 : ℝ) else 0) - (if i = b then 1 else 0)| =
          (if i = a then (1 : ℝ) else 0) + (if i = b then (1 : ℝ) else 0) := by
      intro i
      by_cases ha : i = a
      · have hb : i ≠ b := by rintro rfl; exact hab ha.symm
        rw [if_pos ha, if_neg hb, sub_zero, abs_one, add_zero]
      · by_cases hb : i = b
        · rw [if_neg ha, if_pos hb, zero_sub, abs_neg, abs_one, zero_add]
        · rw [if_neg ha, if_neg hb, sub_zero, abs_zero, add_zero]
    simp_rw [h]
    rw [Finset.sum_add_distrib, Fintype.sum_ite_eq' a (fun _ => (1 : ℝ)),
      Fintype.sum_ite_eq' b (fun _ => (1 : ℝ))]
    norm_num

private lemma normOne_hammingPt {n : ℕ} (x : Fin (n + 1) × Fin (n + 1)) :
    normOne (hammingPt n x) = 2 := by
  unfold normOne
  rw [Fintype.sum_sum_type]
  change (∑ i : Fin (n + 1), |if i = x.1 then (1 : ℝ) else 0|) +
      (∑ j : Fin (n + 1), |if j = x.2 then (1 : ℝ) else 0|) = 2
  rw [sum_abs_indicator, sum_abs_indicator]
  norm_num

private lemma normOne_sub_hammingPt {n : ℕ} (x y : Fin (n + 1) × Fin (n + 1)) :
    normOne (hammingPt n x - hammingPt n y) =
      (if x.1 = y.1 then 0 else 2) + (if x.2 = y.2 then 0 else 2) := by
  unfold normOne
  rw [Fintype.sum_sum_type]
  change (∑ i : Fin (n + 1), |(if i = x.1 then (1 : ℝ) else 0) - (if i = y.1 then 1 else 0)|) +
      (∑ j : Fin (n + 1), |(if j = x.2 then (1 : ℝ) else 0) - (if j = y.2 then 1 else 0)|) = _
  rw [sum_abs_sub_indicator, sum_abs_sub_indicator]

private lemma gram_hammingPt {n : ℕ} (x y : Fin (n + 1) × Fin (n + 1)) :
    gram (hammingPt n) x y =
      -4 + (if y.1 = x.1 then 6 else 0) + (if y.2 = x.2 then 6 else 0) -
        (if y = x then 4 else 0) := by
  unfold gram
  rw [normOne_hammingPt, normOne_hammingPt, normOne_sub_hammingPt]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2
  · have hxy : y = x := Prod.ext h1.symm h2.symm
    rw [if_pos h1, if_pos h2, if_pos h1.symm, if_pos h2.symm, if_pos hxy]
    norm_num
  · have hxy : y ≠ x := fun h => h2 (congrArg Prod.snd h).symm
    rw [if_pos h1, if_neg h2, if_pos h1.symm, if_neg (Ne.symm h2), if_neg hxy]
    norm_num
  · have hxy : y ≠ x := fun h => h1 (congrArg Prod.fst h).symm
    rw [if_neg h1, if_pos h2, if_neg (Ne.symm h1), if_pos h2.symm, if_neg hxy]
    norm_num
  · have hxy : y ≠ x := fun h => h1 (congrArg Prod.fst h).symm
    rw [if_neg h1, if_neg h2, if_neg (Ne.symm h1), if_neg (Ne.symm h2), if_neg hxy]
    norm_num

private lemma eigvec_row_sum {n : ℕ} (j : Fin n × Fin n) (a : Fin (n + 1)) :
    ∑ b : Fin (n + 1), eigvec n j (a, b) = 0 := by
  have h : ∀ b : Fin (n + 1), eigvec n j (a, b) =
      ((if a = j.1.succ then (1 : ℝ) else 0) - (if a = 0 then 1 else 0)) *
      ((if b = j.2.succ then (1 : ℝ) else 0) - (if b = 0 then 1 else 0)) := fun _ => rfl
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib,
    Fintype.sum_ite_eq' j.2.succ (fun _ => (1 : ℝ)),
    Fintype.sum_ite_eq' (0 : Fin (n + 1)) (fun _ => (1 : ℝ)), sub_self, mul_zero]

private lemma eigvec_col_sum {n : ℕ} (j : Fin n × Fin n) (b : Fin (n + 1)) :
    ∑ a : Fin (n + 1), eigvec n j (a, b) = 0 := by
  have h : ∀ a : Fin (n + 1), eigvec n j (a, b) =
      ((if a = j.1.succ then (1 : ℝ) else 0) - (if a = 0 then 1 else 0)) *
      ((if b = j.2.succ then (1 : ℝ) else 0) - (if b = 0 then 1 else 0)) := fun _ => rfl
  simp_rw [h]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib,
    Fintype.sum_ite_eq' j.1.succ (fun _ => (1 : ℝ)),
    Fintype.sum_ite_eq' (0 : Fin (n + 1)) (fun _ => (1 : ℝ)), sub_self, zero_mul]

theorem OMA.solution : type_of% @OMA.S_mo_355416.main := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  refine ⟨Fin (n + 1) × Fin (n + 1), Fin n × Fin n, Fin (n + 1) ⊕ Fin (n + 1),
    inferInstance, inferInstance, inferInstance, hammingPt n, hammingPt_injective n, ?_,
    eigvec n, ?_, ?_, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    positivity
  · rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hpt := congrFun hg (j.1.succ, j.2.succ)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hpt
    have hval : ∀ k : Fin n × Fin n,
        g k * eigvec n k (j.1.succ, j.2.succ) = if k = j then g k else 0 := by
      intro k
      unfold eigvec
      dsimp only
      rw [if_neg (Fin.succ_ne_zero j.1), if_neg (Fin.succ_ne_zero j.2), sub_zero, sub_zero]
      by_cases hk : k = j
      · subst hk
        rw [if_pos rfl, if_pos rfl, if_pos rfl, mul_one, mul_one]
      · rw [if_neg hk]
        by_cases h1 : j.1.succ = k.1.succ
        · have h2 : j.2.succ ≠ k.2.succ := fun h2 =>
            hk (Prod.ext (Fin.succ_injective _ h1).symm (Fin.succ_injective _ h2).symm)
          rw [if_pos h1, if_neg h2, mul_zero, mul_zero]
        · rw [if_neg h1, zero_mul, mul_zero]
    simp_rw [hval] at hpt
    rw [Fintype.sum_ite_eq' j g] at hpt
    exact hpt
  · intro j
    refine ⟨-4, by norm_num, fun x => ?_⟩
    have hterm : ∀ y : Fin (n + 1) × Fin (n + 1),
        gram (hammingPt n) x y * eigvec n j y =
          (-4) * eigvec n j y +
          (if y.1 = x.1 then 6 * eigvec n j y else 0) +
          (if y.2 = x.2 then 6 * eigvec n j y else 0) -
          (if y = x then 4 * eigvec n j y else 0) := by
      intro y
      rw [gram_hammingPt]
      by_cases h1 : y.1 = x.1 <;> by_cases h2 : y.2 = x.2
      · have hxy : y = x := Prod.ext h1 h2
        simp only [if_pos h1, if_pos h2, if_pos hxy]
        ring
      · have hxy : y ≠ x := fun h => h2 (congrArg Prod.snd h)
        simp only [if_pos h1, if_neg h2, if_neg hxy]
        ring
      · have hxy : y ≠ x := fun h => h1 (congrArg Prod.fst h)
        simp only [if_neg h1, if_pos h2, if_neg hxy]
        ring
      · have hxy : y ≠ x := fun h => h1 (congrArg Prod.fst h)
        simp only [if_neg h1, if_neg h2, if_neg hxy]
        ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have htot : ∑ y : Fin (n + 1) × Fin (n + 1), (-4 : ℝ) * eigvec n j y = 0 := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      simp only [eigvec_row_sum, Finset.sum_const_zero, mul_zero]
    have hrow : ∑ y : Fin (n + 1) × Fin (n + 1),
        (if y.1 = x.1 then 6 * eigvec n j y else 0) = 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun a _ => ?_
      dsimp only
      by_cases ha : a = x.1
      · simp only [if_pos ha, ← Finset.mul_sum, eigvec_row_sum, mul_zero]
      · simp only [if_neg ha, Finset.sum_const_zero]
    have hcol : ∑ y : Fin (n + 1) × Fin (n + 1),
        (if y.2 = x.2 then 6 * eigvec n j y else 0) = 0 := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_eq_zero fun b _ => ?_
      dsimp only
      by_cases hb : b = x.2
      · simp only [if_pos hb, ← Finset.mul_sum, eigvec_col_sum, mul_zero]
      · simp only [if_neg hb, Finset.sum_const_zero]
    have hdiag : ∑ y : Fin (n + 1) × Fin (n + 1),
        (if y = x then 4 * eigvec n j y else 0) = 4 * eigvec n j x :=
      Fintype.sum_ite_eq' x (fun y => 4 * eigvec n j y)
    rw [htot, hrow, hcol, hdiag]
    ring
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h1 : 2 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) * ε - 2) (Nat.cast_nonneg (α := ℝ) n)]
