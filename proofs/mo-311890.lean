import OMAStatements.S_mo_311890
import Mathlib

open Real Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_311890.main := by
  unfold OMA.S_mo_311890.Q
  have hc : ∀ x, cosh x ≠ 0 := fun x => (cosh_pos x).ne'
  have hQd : ∀ x, HasDerivAt (fun y => (cosh y)⁻¹) (-(sinh x) / cosh x ^ 2) x := fun x =>
    (hasDerivAt_cosh x).fun_inv (hc x)
  have hdQ : deriv (fun y => (cosh y)⁻¹) = fun x => -(sinh x) / cosh x ^ 2 :=
    funext fun x => (hQd x).deriv
  have h2 : ∀ x, HasDerivAt (fun x => -(sinh x) / cosh x ^ 2)
      ((-(cosh x) * cosh x ^ 2 - -(sinh x) * (2 * cosh x * sinh x)) / (cosh x ^ 2) ^ 2) x := by
    intro x
    have hp : HasDerivAt (fun y => cosh y ^ 2) (2 * cosh x * sinh x) x := by
      have := (hasDerivAt_cosh x).fun_pow 2
      simpa [mul_comm, mul_assoc, mul_left_comm] using this
    exact (hasDerivAt_sinh x).fun_neg.fun_div hp (pow_ne_zero 2 (hc x))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_cosh.inv hc
  · intro x
    rw [hdQ, (h2 x).deriv]
    have hcx := hc x
    have hid : cosh x ^ 2 = sinh x ^ 2 + 1 := cosh_sq x
    field_simp
    rw [hid]
    ring
  · rw [hdQ]; simp
  · intro x; exact inv_pos.mpr (cosh_pos x)
  · have hcosh : Tendsto cosh atTop atTop := by
      refine tendsto_atTop_mono (fun x => ?_) (tendsto_exp_atTop.atTop_div_const two_pos)
      rw [cosh_eq]
      linarith [exp_pos (-x)]
    exact tendsto_inv_atTop_zero.comp hcosh
