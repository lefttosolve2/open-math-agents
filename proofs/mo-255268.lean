import OMAStatements.S_mo_255268
import Mathlib
open Real MeasureTheory
private lemma cz (k : ℕ) (hk : k ≠ 0) : (∫ x in (0:ℝ)..2*π, cos (x*k)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_right, integral_cos]
  have e : 2*π*(k:ℝ) = (2*k : ℕ)*π := by push_cast; ring
  rw [e, Real.sin_nat_mul_pi]
  simp
  exact_mod_cast hk
private lemma val4 : (∫ x in (0:ℝ)..2*π, cos x ^ 4) = 3*π/4 := by
  have eqn (x : ℝ) : cos x ^ 4 = (3 + 4*cos (x*2) + cos (x*4))/8 := by
    rw [show x*4 = 2*(2*x) by ring, show x*2 = 2*x by ring]
    simp only [cos_two_mul]
    ring
  simp_rw [eqn]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  · have a := cz 2 (by decide)
    have b := cz 4 (by decide)
    norm_num only [Nat.cast_ofNat] at a b
    rw [a,b]; simp; ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_255268.main := by
  refine ⟨val4, ?_⟩
  intro C h
  rw [val4] at h
  apply le_of_not_gt
  intro hc
  nlinarith [mul_lt_mul_of_pos_right hc Real.pi_pos]
