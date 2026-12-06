import OMAStatements.S_mo_429443
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429443.main := by
  dsimp only
  constructor
  · rw [UniformSpace.toTopologicalSpace_comap]
    ext s
    rw [isOpen_induced_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht.preimage Real.continuous_exp
    · intro hs
      refine ⟨Set.Ioi 0 ∩ Real.log ⁻¹' s, ?_, ?_⟩
      · have hcont : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
          Real.continuousOn_log.mono fun x hx => ne_of_gt hx
        exact hcont.isOpen_inter_preimage isOpen_Ioi hs
      · ext x
        simp [Real.log_exp, Real.exp_pos]
  · intro hEq
    have huc : UniformContinuous Real.exp := by
      have h1 : @UniformContinuous ℝ ℝ (UniformSpace.comap Real.exp inferInstance) inferInstance Real.exp :=
        uniformContinuous_comap
      rwa [hEq] at h1
    obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp huc 1 zero_lt_one
    set a : ℝ := Real.log (4 / δ)
    set b : ℝ := a + δ / 2
    have hdist : dist b a < δ := by
      rw [Real.dist_eq]
      have hsub : b - a = δ / 2 := by ring
      rw [hsub, abs_of_pos (half_pos hδpos)]
      linarith
    have hlt : dist (Real.exp b) (Real.exp a) < 1 := hδ hdist
    have hexp_a : Real.exp a = 4 / δ := Real.exp_log (div_pos (by norm_num) hδpos)
    have hexp_b : Real.exp b = Real.exp a * Real.exp (δ / 2) := by
      dsimp only [b]
      exact Real.exp_add a (δ / 2)
    have hge : 1 + δ / 2 ≤ Real.exp (δ / 2) := by
      have := Real.add_one_le_exp (δ / 2)
      linarith
    have hpos_a : 0 < Real.exp a := Real.exp_pos a
    have hdiff : 2 ≤ Real.exp b - Real.exp a := by
      rw [hexp_b]
      have h1 : Real.exp a * (δ / 2) ≤ Real.exp a * Real.exp (δ / 2) - Real.exp a := by
        nlinarith
      have h2 : Real.exp a * (δ / 2) = 2 := by
        rw [hexp_a]
        field_simp [ne_of_gt hδpos]
        ring
      linarith
    rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hlt
    linarith
