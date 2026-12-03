import OMAStatements.S_arxiv_1801_07206

open Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_1801_07206.main := by
  intro L hL lam k w q D
  dsimp only
  intro hcont hderiv hineq
  set α := lam - ‖k‖ ^ 2 / 2 with hα
  have part1 : ∀ t > 0, D t / 2 + α * ‖w t‖ ^ 2 ≤ 0 := by
    intro t ht
    have h := hineq t ht
    have hcs : |inner ℝ k (w t)| ≤ ‖k‖ * ‖w t‖ := abs_real_inner_le_norm _ _
    have hsq : (inner ℝ k (w t)) ^ 2 ≤ ‖k‖ ^ 2 * ‖w t‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [hα]
    nlinarith [sq_nonneg (q t - inner ℝ k (w t))]
  refine ⟨part1, ?_⟩
  intro t ht
  let g : ℝ → ℝ := fun s => ‖w s‖ ^ 2 * Real.exp (2 * α * s)
  have hasD : ∀ s > 0, HasDerivAt g
      (D s * Real.exp (2 * α * s) + ‖w s‖ ^ 2 * (Real.exp (2 * α * s) * (2 * α))) s := by
    intro s hs
    have h1 : HasDerivAt (fun y : ℝ => 2 * α * y) (2 * α) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * α)
    exact (hderiv s hs).mul h1.exp
  have hg : AntitoneOn g (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact hcont.mul (Continuous.continuousOn (by fun_prop))
    · rw [interior_Ici]
      intro s hs
      exact (hasD s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro s hs
      rw [(hasD s hs).deriv]
      have he := Real.exp_pos (2 * α * s)
      nlinarith [mul_nonneg he.le (neg_nonneg.2 (part1 s hs))]
  have hgt : g t ≤ g 0 := hg (Set.mem_Ici.2 le_rfl) ht ht
  simp only [g, mul_zero, Real.exp_zero, mul_one] at hgt
  have hmul : Real.exp (2 * α * t) * Real.exp (-2 * α * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have h2 := mul_le_mul_of_nonneg_right hgt (Real.exp_pos (-2 * α * t)).le
  calc ‖w t‖ ^ 2 = ‖w t‖ ^ 2 * (Real.exp (2 * α * t) * Real.exp (-2 * α * t)) := by
        rw [hmul, mul_one]
    _ = ‖w t‖ ^ 2 * Real.exp (2 * α * t) * Real.exp (-2 * α * t) := by ring
    _ ≤ ‖w 0‖ ^ 2 * Real.exp (-2 * α * t) := h2
