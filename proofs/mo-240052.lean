import OMAStatements.S_mo_240052
import Mathlib

open MeasureTheory Set InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_240052.main := by
  intro H _ _ _ b lam T hT psi hc hp f hf
  have hpos : ∀ n, 0 < ∫ t in (0:ℝ)..T, psi t * Real.exp (-lam n * (T - t)) := by
    intro n
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · apply Continuous.intervalIntegrable
      fun_prop
    · intro t ht
      exact mul_pos (hp t (Ioo_subset_Icc_self ht)) (Real.exp_pos _)
    · exact hT
  have h0 : ∀ n, ⟪b n, f⟫_ℝ = 0 := by
    intro n
    have := hf n
    rw [inner_smul_right] at this
    rw [real_inner_comm]
    exact (mul_eq_zero.mp this).resolve_left (hpos n).ne'
  have hr : b.repr f = 0 := by
    ext n
    simp [HilbertBasis.repr_apply_apply, h0 n]
  simpa using congrArg b.repr.symm hr
