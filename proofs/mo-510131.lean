import OMAStatements.S_mo_510131
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_510131.main := by
  dsimp only
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · exact (contDiff_fst.mul (contDiff_snd.add contDiff_const)).contDiffOn
  · intro t x ht _
    have ht0 : t ≠ 0 := ne_of_gt ht
    let e : ℝ ≃L[ℝ] ℝ :=
      { toFun := fun y : ℝ => t * y
        invFun := fun y : ℝ => t⁻¹ * y
        map_add' := by
          intro a b
          change t * (a + b) = t * a + t * b
          ring
        map_smul' := by
          intro c a
          change t * (c * a) = c * (t * a)
          ring
        left_inv := by
          intro y
          change t⁻¹ * (t * y) = y
          rw [← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
        right_inv := by
          intro y
          change t * (t⁻¹ * y) = y
          rw [← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hder : HasFDerivAt (fun y : ℝ => t * (y + 1))
        (t • ContinuousLinearMap.id ℝ ℝ) x := by
      simpa using ((hasFDerivAt_id x).add_const (1 : ℝ)).const_mul t
    have heq : (e : ℝ →L[ℝ] ℝ) = t • ContinuousLinearMap.id ℝ ℝ := by
      ext y
      simp [e]
    refine ⟨e, ?_⟩
    rw [hder.fderiv]
    exact heq
  · rintro ⟨ε, hε, u, hu, hu0, hzero⟩
    obtain ⟨δ, hδ, hδprop⟩ :=
      (Metric.continuousWithinAt_iff.mp (hu 0 ⟨le_rfl, hε⟩)) 1 zero_lt_one
    let t : ℝ := min (ε / 2) (δ / 2)
    have htpos : 0 < t := by
      exact lt_min (by positivity) (by positivity)
    have htmem : t ∈ Set.Ico (0 : ℝ) ε := by
      refine ⟨le_of_lt htpos, ?_⟩
      calc
        t ≤ ε / 2 := min_le_left _ _
        _ < ε := by linarith
    have htdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos htpos]
      calc
        t ≤ δ / 2 := min_le_right _ _
        _ < δ := by linarith
    have hadd : u t + 1 = 0 :=
      (mul_eq_zero.mp (hzero t htmem)).resolve_left (ne_of_gt htpos)
    have hut : u t = -1 := by linarith
    have hclose : dist (u t) (u 0) < 1 := hδprop htmem htdist
    rw [hut, hu0] at hclose
    norm_num [Real.dist_eq] at hclose
