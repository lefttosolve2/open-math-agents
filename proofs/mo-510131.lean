import OMAStatements.S_mo_510131
import Mathlib

/-!
f (t, y) = t * (y + 1) is smooth and, for t > 0, its derivative in y is multiplication by
t, an isomorphism. But f (t, u t) = 0 with t > 0 forces u t = -1, which is incompatible with
continuity of u at 0 and u 0 = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_510131.main := by
  intro f
  refine ⟨zero_mul _, ?_, ?_, ?_⟩
  · exact (contDiff_fst.mul (contDiff_snd.add contDiff_const)).contDiffOn
  · intro t x ht _
    have hd : HasDerivAt (fun y : ℝ => f (t, y)) (t * 1) x :=
      HasDerivAt.const_mul t (HasDerivAt.add_const (1 : ℝ) (hasDerivAt_id' (x := x)))
    have h1 : t * 1 ≠ 0 := by rw [mul_one]; exact ht.ne'
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (t * 1) h1),
      (hd.hasFDerivAt_equiv h1).fderiv.symm⟩
  · rintro ⟨ε, hε, u, hu, hu0, hf⟩
    obtain ⟨δ, hδ, hδu⟩ := Metric.continuousWithinAt_iff.mp
      (hu 0 (Set.left_mem_Ico.mpr hε)) (1 / 2) (by norm_num)
    have ht0 : 0 < min δ ε / 2 := half_pos (lt_min hδ hε)
    have htε : min δ ε / 2 < ε := by linarith [min_le_right δ ε]
    have htδ : min δ ε / 2 < δ := by linarith [min_le_left δ ε]
    have hmem : min δ ε / 2 ∈ Set.Ico (0 : ℝ) ε := ⟨ht0.le, htε⟩
    have h3 : (min δ ε / 2) * (u (min δ ε / 2) + 1) = 0 := hf _ hmem
    have h2 : u (min δ ε / 2) = -1 := by
      rcases mul_eq_zero.mp h3 with h | h
      · linarith
      · linarith
    have h4 := hδu hmem (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htδ)
    rw [h2, hu0, Real.dist_eq] at h4
    norm_num at h4
