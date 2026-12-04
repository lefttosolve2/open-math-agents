import OMAStatements.S_arxiv_2502_00624

open Matrix
open scoped BigOperators

private theorem triangular_pow_zero {K : Type} [Field K] {m : ℕ}
    (L : Matrix (Fin m) (Fin m) K) (hL : ∀ i j, i ≤ j → L i j = 0) :
    L ^ m = 0 := by
  have hpow (k : ℕ) (i j : Fin m) (h : i.val < j.val + k) : (L ^ k) i j = 0 := by
    induction k generalizing i j with
    | zero =>
      rw [pow_zero, Matrix.one_apply_ne]
      intro hij
      have := congrArg Fin.val hij
      omega
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro x _
      by_cases hx : x ≤ j
      · rw [hL x j hx, mul_zero]
      · have hx' : j.val < x.val := Fin.lt_def.mp (lt_of_not_ge hx)
        rw [ih i x (by omega), zero_mul]
  ext i j
  exact hpow m i j (by omega)

private theorem unit_triangular_inv {K : Type} [Field K] {m : ℕ}
    (L : Matrix (Fin m) (Fin m) K) (hL : ∀ i j, i ≤ j → L i j = 0) :
    (1 + L)⁻¹ = ∑ k ∈ Finset.range m, (-L) ^ k := by
  have hzero : (-L) ^ m = 0 := by rw [neg_pow, triangular_pow_zero L hL, mul_zero]
  apply Matrix.inv_eq_left_inv
  simpa only [sub_neg_eq_add, hzero, sub_zero] using geom_sum_mul_neg (-L) m

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_00624.main := by
  intro K _ m L d hL hd
  let D := diagonal d
  have hunit : D * diagonal (fun i => (d i)⁻¹) = 1 := by
    change diagonal d * diagonal (fun i => (d i)⁻¹) = 1
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hd i)
  have hinv : D⁻¹ = diagonal (fun i => (d i)⁻¹) := Matrix.inv_eq_right_inv hunit
  have hDL : ∀ i j, i ≤ j → (D⁻¹ * L) i j = 0 := by
    intro i j hij
    rw [hinv, Matrix.diagonal_mul, hL i j hij, mul_zero]
  change _ ∧ (D + L)⁻¹ = _ * D⁻¹
  refine ⟨unit_triangular_inv L hL, ?_⟩
  have hfactor : D + L = D * (1 + D⁻¹ * L) := by
    rw [mul_add, mul_one, ← mul_assoc, hinv, hunit, one_mul]
  rw [hfactor, Matrix.mul_inv_rev, unit_triangular_inv _ hDL]
