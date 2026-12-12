import OMAStatements.S_mo_452651
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_452651.main := by
  intro P hP a ha
  by_contra hcon
  push Not at hcon
  choose c hc using hcon
  have gen : ∀ (v b : Fin 3 → ℝ), 0 < v ⬝ᵥ v →
      1 / Real.sqrt 2 < |(Real.sqrt (v ⬝ᵥ v))⁻¹ • v ⬝ᵥ b| → v ⬝ᵥ v < 2 * (v ⬝ᵥ b) ^ 2 := by
    intro v b hv h
    rw [smul_dotProduct, smul_eq_mul, abs_mul, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hv)] at h
    have h0 : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
    have h3 := pow_lt_pow_left₀ h h0 two_ne_zero
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), mul_pow, inv_pow, Real.sq_sqrt hv.le,
      sq_abs, inv_mul_eq_div, lt_div_iff₀ hv] at h3
    linarith
  have key : ∀ i, P i ⬝ᵥ P i < 2 * (P i ⬝ᵥ a (c i)) ^ 2 := by
    intro i
    refine gen (P i) (a (c i)) ?_ (hc i)
    fin_cases i <;> simp [hP, dotProduct, Fin.sum_univ_three] <;> norm_num
  -- Two orthogonal points never share a cap: `P i`, `P j` and `w = P i × P j` are pairwise orthogonal,
  -- so the unit vector `a` has `(P i ⬝ a)²/|P i|² + (P j ⬝ a)²/|P j|² ≤ 1`, while each term exceeds `1/2`.
  have pair (i j : Fin 13) (h : (c i).val = (c j).val) :
      P i ⬝ᵥ P i < 2 * (P i ⬝ᵥ a (c i)) ^ 2 ∧ P j ⬝ᵥ P j < 2 * (P j ⬝ᵥ a (c i)) ^ 2 ∧
        0 ≤ (crossProduct (P i) (P j) ⬝ᵥ a (c i)) ^ 2 ∧ a (c i) ⬝ᵥ a (c i) = 1 :=
    ⟨key i, Fin.ext h ▸ key j, sq_nonneg _, ha _⟩
  have hall : ∀ p ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 5), (1, 6), (2, 7), (2, 8), (3, 4),
      (3, 10), (3, 12), (4, 9), (4, 11), (5, 6), (5, 11), (5, 12), (6, 9), (6, 10), (7, 8), (7, 10),
      (7, 11), (8, 9), (8, 12)] : List (Fin 13 × Fin 13)), (c p.1).val ≠ (c p.2).val := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals
      intro h
      obtain ⟨h1, h2, hw, hu⟩ := pair _ _ h
      simp only [hP, dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1 h2 hw hu
      nlinarith
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hall
  have b : ∀ i, (c i).val < 3 := fun i => (c i).isLt
  have := b 0; have := b 1; have := b 2; have := b 3; have := b 4; have := b 5; have := b 6
  have := b 7; have := b 8; have := b 9; have := b 10; have := b 11; have := b 12
  omega
