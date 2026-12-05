import OMAStatements.S_mo_306963
import Mathlib

/-!
pd p q = π/2 iff the inner product vanishes (arccos x = π/2 iff x = 0). For orthonormal p, q
the inner product of arc p q s and arc p q t is cos (t - s), which gives the unit norm, the
distance t - s for 0 ≤ s ≤ t ≤ π/2, and pd p (arc p q t) = arccos |cos t| ≤ π/2 < t.
-/

open OMA.S_mo_306963 in
theorem OMA.solution : type_of% @OMA.S_mo_306963.main := by
  intro n _ p hp
  have key : ∀ q : V n, pd p q = Real.pi / 2 ↔ inner ℝ p q = 0 := by
    intro q
    rw [pd, Real.arccos_eq_pi_div_two, abs_eq_zero]
  refine ⟨Set.ext fun q => and_congr_right fun _ => key q, ?_⟩
  intro q hq hpd
  have hpq : inner ℝ p q = 0 := (key q).mp hpd
  have hqp : inner ℝ q p = 0 := by
    rw [real_inner_comm]
    exact hpq
  have hpp : inner ℝ p p = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hqq : inner ℝ q q = 1 := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
  have hin : ∀ s t, inner ℝ (arc p q s) (arc p q t) = Real.cos (t - s) := by
    intro s t
    rw [Real.cos_sub]
    simp only [arc, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hpp, hqq, hpq, hqp]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [arc]
  · simp [arc]
  · intro t
    have h2 : ‖arc p q t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hin, sub_self, Real.cos_zero]
    have h0 := norm_nonneg (arc p q t)
    nlinarith
  · intro s t hs hst ht
    rw [pd, hin, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩),
      Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])]
  · intro t ht
    have hpt : inner ℝ p (arc p q t) = Real.cos t := by
      simp only [arc, inner_add_right, real_inner_smul_right, hpp, hpq]
      ring
    rw [pd, hpt]
    have := Real.arccos_le_pi_div_two.mpr (abs_nonneg (Real.cos t))
    linarith
