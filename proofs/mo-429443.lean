import OMAStatements.S_mo_429443
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-429443`

Shows that pulling back the standard metric uniformity on `ℝ` along `Real.exp` induces the
ordinary topology on `ℝ` (since `Real.exp` is a homeomorphism onto `Set.Ioi 0` with inverse
`Real.log`), yet yields a distinct uniformity because `Real.exp` is not uniformly continuous on `ℝ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_429443.main := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [UniformSpace.toTopologicalSpace_comap, TopologicalSpace.ext_iff]
    intro s
    rw [isOpen_induced_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht.preimage Real.continuous_exp
    · intro hs
      have hlog : ContinuousOn Real.log (Set.Ioi (0 : ℝ)) :=
        Real.continuousOn_log.mono fun x hx => ne_of_gt hx
      refine ⟨Set.Ioi (0 : ℝ) ∩ Real.log ⁻¹' s, hlog.isOpen_inter_preimage isOpen_Ioi hs, ?_⟩
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioi, Real.exp_pos, Real.log_exp,
        true_and]
  · intro h
    have hmem : Prod.map Real.exp Real.exp ⁻¹' {p : ℝ × ℝ | dist p.1 p.2 < 1} ∈
        @uniformity ℝ (UniformSpace.comap Real.exp inferInstance) :=
      Filter.preimage_mem_comap (Metric.dist_mem_uniformity zero_lt_one)
    rw [h] at hmem
    obtain ⟨δ, hδ, hdist⟩ := Metric.mem_uniformity_dist.mp hmem
    let a : ℝ := Real.log (2 / δ)
    let b : ℝ := a + δ / 2
    have hab : dist a b < δ := by
      rw [Real.dist_eq]
      have hsub : a - b = -(δ / 2) := by dsimp only [b]; ring
      rw [hsub, abs_neg, abs_of_pos (half_pos hδ)]
      linarith
    have hexp : dist (Real.exp a) (Real.exp b) < 1 := hdist hab
    rw [Real.dist_eq] at hexp
    have ha : Real.exp a = 2 / δ := Real.exp_log (div_pos (by norm_num) hδ)
    have hge : 1 ≤ Real.exp b - Real.exp a := by
      have h1 : δ / 2 + 1 ≤ Real.exp (δ / 2) := Real.add_one_le_exp (δ / 2)
      have h2 : Real.exp b - Real.exp a = (2 / δ) * (Real.exp (δ / 2) - 1) := by
        dsimp only [b]
        rw [Real.exp_add, ha]
        ring
      rw [h2]
      have h3 : (2 / δ) * (δ / 2) ≤ (2 / δ) * (Real.exp (δ / 2) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by norm_num) hδ.le)
      have h4 : (2 / δ) * (δ / 2) = 1 := by
        rw [div_mul_div_comm, mul_comm (2 : ℝ) δ, div_self (mul_ne_zero hδ.ne' (by norm_num))]
      linarith
    have hle : Real.exp b - Real.exp a ≤ |Real.exp a - Real.exp b| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
