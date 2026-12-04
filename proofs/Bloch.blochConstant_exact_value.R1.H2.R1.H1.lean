import OMAReductions.R_Bloch_blochConstant_exact_value_R1_H2_R1

/-!
# Proof of `OMA.R_Bloch_blochConstant_exact_value_R1_H2_R1.H1`

Shows that if every translation-normalized holomorphic function on the unit disk (`f 0 = 0`,
`deriv f 0 = 1`) has a schlicht disk of every positive radius `B` strictly below the
Ahlfors-Grunsky constant, then the Ahlfors-Grunsky constant is a lower bound for
`Bloch.blochConstant`.
-/

theorem OMA.solution : OMA.R_Bloch_blochConstant_exact_value_R1_H2_R1.H1 := by
  intro h
  set C : ℝ :=
    Real.Gamma (1 / 3) * Real.Gamma (11 / 12) /
      (Real.Gamma (1 / 4) * Real.sqrt (1 + Real.sqrt 3))
  let A : Set ℝ :=
    {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) → deriv f 0 = 1 →
      ∃ S, IsOpen S ∧ S ⊆ Metric.ball 0 1 ∧ ∃ x, f '' S = Metric.ball x B ∧ Set.InjOn f S}
  change C ≤ sSup A
  have hBdd : BddAbove A := by
    refine ⟨1, fun B hB => ?_⟩
    rcases hB id differentiableOn_id (by simp) with ⟨S, -, hS, x, hball, -⟩
    simp only [Set.image_id] at hball
    by_cases hpos : (0 : ℝ) < B
    · exact Bloch.radius_le_of_ball_subset_ball (𝕜 := ℂ) hpos (hball ▸ hS)
    · linarith
  have h0_mem : (0 : ℝ) ∈ A := by
    intro f _ _
    exact ⟨∅, isOpen_empty, Set.empty_subset _, 0, by simp⟩
  have h0_le : (0 : ℝ) ≤ sSup A := le_csSup hBdd h0_mem
  refine le_of_forall_lt_imp_le_of_dense fun B hB_lt => ?_
  by_cases hB_pos : 0 < B
  · refine le_csSup hBdd ?_
    intro f hf hf'
    let g : ℂ → ℂ := fun z => f z - f 0
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
      hf.sub (differentiableOn_const (f 0))
    have hg0 : g 0 = 0 := sub_self (f 0)
    have hg' : deriv g 0 = 1 := by
      simpa [g, deriv_sub_const] using hf'
    rcases h B hB_pos hB_lt g hg_diff hg0 hg' with ⟨S, hS_open, hS_sub, x, hS_img, hS_inj⟩
    refine ⟨S, hS_open, hS_sub, x + f 0, ?_, ?_⟩
    · ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hmem : g z ∈ Metric.ball x B := hS_img ▸ ⟨z, hz, rfl⟩
        rw [Metric.mem_ball, dist_eq_norm] at hmem ⊢
        simpa [g, sub_sub, add_comm] using hmem
      · intro hw
        have hmem : w - f 0 ∈ g '' S := by
          rw [hS_img, Metric.mem_ball, dist_eq_norm]
          rw [Metric.mem_ball, dist_eq_norm] at hw
          simpa [sub_sub, add_comm] using hw
        rcases hmem with ⟨z, hz, hgz⟩
        refine ⟨z, hz, ?_⟩
        exact sub_left_inj.mp hgz
    · intro z₁ hz₁ z₂ hz₂ hfeq
      exact hS_inj hz₁ hz₂ (by simp [g, hfeq])
  · exact le_trans (le_of_not_gt hB_pos) h0_le
