import OMAStatements.S_arxiv_1801_07206

namespace OMA.P_arxiv_1801_07206

open OMA.S_arxiv_1801_07206

theorem solution : ∀ (L : ℝ), 0 < L → ∀ (lam : ℝ) (k : State L)
    (w : ℝ → State L) (q D : ℝ → ℝ),
    let E := fun t => ‖w t‖ ^ 2
    let α := lam - ‖k‖ ^ 2 / 2
    ContinuousOn E (Set.Ici 0) →
    (∀ t > 0, HasDerivAt E (D t) t) →
    (∀ t > 0, D t / 2 + lam * E t ≤
      -(q t) ^ 2 / 2 + q t * inner ℝ k (w t)) →
    (∀ t > 0, D t / 2 + α * E t ≤ 0) ∧
      ∀ t ≥ 0, E t ≤ E 0 * Real.exp (-2 * α * t) := by
  intro L _ lam k w q D E α hE_cont hE_deriv h_ineq
  have hdiff : ∀ t > 0, D t / 2 + α * E t ≤ 0 := by
    intro t ht
    have h1 := h_ineq t ht
    have hcs : |inner ℝ k (w t)| ≤ ‖k‖ * ‖w t‖ := abs_real_inner_le_norm k (w t)
    have hprod : q t * inner ℝ k (w t) ≤ |q t| * (‖k‖ * ‖w t‖) := by
      calc q t * inner ℝ k (w t) ≤ |q t * inner ℝ k (w t)| := le_abs_self _
        _ = |q t| * |inner ℝ k (w t)| := abs_mul _ _
        _ ≤ |q t| * (‖k‖ * ‖w t‖) := mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
    have hsq : 0 ≤ (|q t| - ‖k‖ * ‖w t‖) ^ 2 := sq_nonneg _
    have hq2 : |q t| ^ 2 = (q t) ^ 2 := sq_abs (q t)
    dsimp only [E, α] at h1 ⊢
    nlinarith
  refine ⟨hdiff, ?_⟩
  intro T hT
  by_cases hT0 : T = 0
  · subst hT0; simp
  · have hT_pos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
    let F : ℝ → ℝ := fun t => E t * Real.exp (2 * α * t)
    have hF_cont : ContinuousOn F (Set.Icc 0 T) :=
      (hE_cont.mono (fun s hs => hs.1)).mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
    have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) T,
        HasDerivAt F ((D t + 2 * α * E t) * Real.exp (2 * α * t)) t := by
      intro t ht
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (2 * α * x))
          (Real.exp (2 * α * t) * (2 * α)) t := by
        have hlin : HasDerivAt (fun x : ℝ => 2 * α * x) (2 * α) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * α)
        exact hlin.exp
      have hprod := (hE_deriv t ht.1).mul hexp
      have heq : D t * Real.exp (2 * α * t) + E t * (Real.exp (2 * α * t) * (2 * α)) =
          (D t + 2 * α * E t) * Real.exp (2 * α * t) := by ring
      rwa [heq] at hprod
    have hanti : AntitoneOn F (Set.Icc 0 T) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hF_cont
      · intro t ht
        rw [interior_Icc] at ht
        exact (hF_deriv t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hF_deriv t ht).deriv]
        have hle : D t + 2 * α * E t ≤ 0 := by linarith [hdiff t ht.1]
        exact mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le
    have hFT : F T ≤ F 0 :=
      hanti (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT
    have hF0 : F 0 = E 0 := by simp [F]
    rw [hF0] at hFT
    have hmul := mul_le_mul_of_nonneg_right hFT (Real.exp_pos (-2 * α * T)).le
    dsimp only [F] at hmul
    rw [mul_assoc, ← Real.exp_add, show 2 * α * T + -2 * α * T = 0 by ring, Real.exp_zero, mul_one] at hmul
    exact hmul

end OMA.P_arxiv_1801_07206

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_07206.main := OMA.P_arxiv_1801_07206.solution
