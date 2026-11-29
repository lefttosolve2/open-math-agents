import OMAStatements.S_arxiv_2312_09310

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_09310.main) := by
  intro h
  have hg : ∀ y q : ℝ, gradient (fun p : ℝ => p * y) q = y := by
    intro y q
    have h1 : HasDerivAt (fun p : ℝ => p * y) y q := by
      simpa using (hasDerivAt_id q).mul_const y
    simpa using h1.hasGradientAt.gradient
  have hg0 : ∀ q : ℝ, gradient (fun y : ℝ => (0:ℝ) * y) q = 0 := by
    intro q
    have h1 : HasDerivAt (fun y : ℝ => (0:ℝ) * y) 0 q := by
      simpa using hasDerivAt_const q (0:ℝ)
    simpa using h1.hasGradientAt.gradient
  have key := h ℝ ℝ Unit (fun _ x _ => x) (fun _ _ _ => 0) (fun _ x p => p * x) (fun _ _ => 0) 0 le_rfl
    (by
      intro t x p
      simp [IsLeast, lowerBounds, mul_comm])
    (by
      intro t
      exact contDiff_snd.mul contDiff_fst)
    (by
      intro l
      simp only [map_zero]
      exact OMA.S_arxiv_2312_09310.Neuron.const 0)
    0 0
  have run : ∀ c : ℝ, OMA.S_arxiv_2312_09310.Run (E := ℝ) (P := ℝ) (fun _ x p => p * x) (fun _ _ => 0) 0
      (fun t => c * Real.exp t) (fun _ => 0) := by
    intro c t _
    dsimp only
    refine ⟨?_, 0, ?_, ?_⟩
    · rw [hg]
      exact (Real.hasDerivAt_exp t).const_mul c
    · simpa using hasDerivAt_const t (0:ℝ)
    · intro φ
      simp
  have r0 := run 0
  simp only [zero_mul] at r0
  obtain ⟨b, hb, H⟩ := key r0 1 one_pos
  have ht : (0:ℝ) ≤ 2 / b := by positivity
  have h2 := H _ _ (run (b/2)) (by
    simp [abs_of_pos hb]
    linarith) rfl (2/b) ht
  rw [sub_zero, Real.norm_eq_abs] at h2
  have h3 := Real.add_one_le_exp (2/b)
  have h4 : b/2 * (2/b + 1) ≤ b/2 * Real.exp (2/b) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : b/2 * (2/b + 1) = 1 + b/2 := by field_simp
  have h6 := le_abs_self (b/2 * Real.exp (2/b))
  linarith
