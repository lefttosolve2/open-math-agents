import OMAStatements.S_mo_272552

namespace OMA.S_mo_272552

private lemma posDef_of_symm_quad {A : Mat 3} (hsymm : A.IsHermitian)
    (hquad : ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < star v ⬝ᵥ A.mulVec v) : A.PosDef :=
  Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsymm, hquad⟩

private lemma w_main : ∃ (n : ℕ) (M : Mat n) (x : Fin n → ℝ),
    (∀ i j, 0 < M i j) ∧ M.PosDef ∧ (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∀ (spd : Bool) (E : Type) [AddCommGroup E] [Module ℝ E]
      (C : Set E) (f : E →ᵃ[ℝ] Mat n),
      Convex ℝ C → f '' C ≠ feasible M x spd := by
  let M : Mat 3 := ![![5, 1, 1], ![1, 50, 1], ![1, 1, 5]]
  let x : Fin 3 → ℝ := ![1, 0, 0]
  have hM_pos : ∀ i j, 0 < M i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [M]
  have hM_herm : M.IsHermitian := by
    ext i j; rw [Matrix.conjTranspose_apply]; fin_cases i <;> fin_cases j <;> norm_num [M]
  have hM_pd : M.PosDef := by
    refine posDef_of_symm_quad hM_herm fun v hv => ?_
    have hv_nz : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hv; ext i; fin_cases i
      · exact h0.1
      · exact h0.2.1
      · exact h0.2.2
    have hq : star v ⬝ᵥ M.mulVec v =
        4 * (v 0) ^ 2 + 49 * (v 1) ^ 2 + 4 * (v 2) ^ 2 + (v 0 + v 1 + v 2) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, M]
      ring
    rw [hq]
    rcases hv_nz with h0 | h1 | h2
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1), sq_nonneg (v 2),
        sq_nonneg (v 0 + v 1 + v 2)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0), sq_nonneg (v 2),
        sq_nonneg (v 0 + v 1 + v 2)]
    · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (v 0), sq_nonneg (v 1),
        sq_nonneg (v 0 + v 1 + v 2)]
  have hx_nn : ∀ i, 0 ≤ x i := by intro i; fin_cases i <;> norm_num [x]
  have hx_sum : ∑ i, x i = 1 := by simp [Fin.sum_univ_three, x]
  refine ⟨3, M, x, hM_pos, hM_pd, hx_nn, hx_sum, ?_⟩
  intro spd E _ _ C f hC heq
  let L1 : Mat 3 := ![![1, 0, 0], ![0, 4 / 5, 1 / 5], ![0, 1 / 5, 4 / 5]]
  let L2 : Mat 3 := ![![3 / 5, 1 / 5, 1 / 5], ![1 / 5, 7 / 10, 1 / 10], ![1 / 5, 1 / 10, 7 / 10]]
  have hL1_pd : L1.PosDef := by
    refine posDef_of_symm_quad
      (by ext i j; rw [Matrix.conjTranspose_apply]; fin_cases i <;> fin_cases j <;> norm_num [L1])
      fun v hv => ?_
    have hv_nz : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra h0; push Not at h0; apply hv; ext i; fin_cases i
      · exact h0.1
      · exact h0.2.1
      · exact h0.2.2
    have hq : star v ⬝ᵥ L1.mulVec v =
        (v 0) ^ 2 + (3 / 5) * (v 1) ^ 2 + (3 / 5) * (v 2) ^ 2 + (1 / 5) * (v 1 + v 2) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, L1]
      ring
    rw [hq]
    rcases hv_nz with h0 | h1 | h2
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 1 + v 2)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0), sq_nonneg (v 2), sq_nonneg (v 1 + v 2)]
    · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 1 + v 2)]
  have hL2_pd : L2.PosDef := by
    refine posDef_of_symm_quad
      (by ext i j; rw [Matrix.conjTranspose_apply]; fin_cases i <;> fin_cases j <;> norm_num [L2])
      fun v hv => ?_
    have hv_nz : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra h0; push Not at h0; apply hv; ext i; fin_cases i
      · exact h0.1
      · exact h0.2.1
      · exact h0.2.2
    have hq : star v ⬝ᵥ L2.mulVec v =
        (1 / 5) * (v 0) ^ 2 + (2 / 5) * (v 1) ^ 2 + (2 / 5) * (v 2) ^ 2 +
          (1 / 5) * (v 0 + v 1) ^ 2 + (1 / 5) * (v 0 + v 2) ^ 2 + (1 / 10) * (v 1 + v 2) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, L2]
      ring
    rw [hq]
    rcases hv_nz with h0 | h1 | h2
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1), sq_nonneg (v 2),
        sq_nonneg (v 0 + v 1), sq_nonneg (v 0 + v 2), sq_nonneg (v 1 + v 2)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0), sq_nonneg (v 2),
        sq_nonneg (v 0 + v 1), sq_nonneg (v 0 + v 2), sq_nonneg (v 1 + v 2)]
    · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (v 0), sq_nonneg (v 1),
        sq_nonneg (v 0 + v 1), sq_nonneg (v 0 + v 2), sq_nonneg (v 1 + v 2)]
  have hL1_mem : L1 ∈ feasible M x spd := by
    refine ⟨?_, ?_, isUnit_iff_ne_zero.mpr (ne_of_gt hL1_pd.det_pos), fun _ => hL1_pd,
      ![5, 1, 1], ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [L1]
    · intro j; fin_cases j <;> simp [Fin.sum_univ_three, L1] <;> norm_num
    · intro i; fin_cases i <;> norm_num
    · ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, L1, M, x] <;> norm_num
  have hL2_mem : L2 ∈ feasible M x spd := by
    refine ⟨?_, ?_, isUnit_iff_ne_zero.mpr (ne_of_gt hL2_pd.det_pos), fun _ => hL2_pd,
      ![1 / 2, 61 / 4, 1 / 4], ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [L2]
    · intro j; fin_cases j <;> simp [Fin.sum_univ_three, L2] <;> norm_num
    · intro i; fin_cases i <;> norm_num
    · ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, L2, M, x] <;> norm_num
  have hconv : Convex ℝ (feasible M x spd) := by
    rw [← heq]
    exact hC.affine_image f
  have hmid : (1 / 2 : ℝ) • L1 + (1 / 2 : ℝ) • L2 ∈ feasible M x spd :=
    hconv hL1_mem hL2_mem (by norm_num) (by norm_num) (by norm_num)
  let Lm : Mat 3 := ![![4 / 5, 1 / 10, 1 / 10], ![1 / 10, 3 / 4, 3 / 20], ![1 / 10, 3 / 20, 3 / 4]]
  have hLm_eq : (1 / 2 : ℝ) • L1 + (1 / 2 : ℝ) • L2 = Lm := by
    ext i j
    change (1 / 2 : ℝ) * L1 i j + (1 / 2 : ℝ) * L2 i j = Lm i j
    fin_cases i <;> fin_cases j <;> norm_num [L1, L2, Lm]
  obtain ⟨_, _, _, _, y, hy_nn, hy_eq⟩ := hmid
  rw [hLm_eq] at hy_eq
  have h0 := congrFun hy_eq 0
  have h1 := congrFun hy_eq 1
  have h2 := congrFun hy_eq 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Lm, M, x] at h0 h1 h2
  have hy2 : 0 ≤ y 2 := hy_nn 2
  linarith

end OMA.S_mo_272552

theorem OMA.solution : type_of% @OMA.S_mo_272552.main := OMA.S_mo_272552.w_main
