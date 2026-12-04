import OMAStatements.S_mo_124923
import Mathlib

-- Problem: mo-124923, the product over i of e0 (x * 0^i) is the geometric series (1 - x)^(-1)
-- Upstream: formal-conjectures statements/mo-124923.lean:0 (declaration OMA.S_mo_124923.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Proof: only the factor i = 0 differs from 1.

theorem OMA.solution : type_of% @OMA.S_mo_124923.main := by
  intro x hx
  have h0 : OMA.S_mo_124923.e0 0 = 1 := by
    unfold OMA.S_mo_124923.e0
    rw [tsum_geometric_of_abs_lt_one (by simp)]
    simp
  have hx' : OMA.S_mo_124923.e0 x = (1 - x)⁻¹ := by
    unfold OMA.S_mo_124923.e0
    exact tsum_geometric_of_abs_lt_one hx
  have key := hasProd_single (f := fun i : ℕ => OMA.S_mo_124923.e0 (x * (0 : ℝ) ^ i)) 0
    (fun i hi => by
      show OMA.S_mo_124923.e0 (x * (0 : ℝ) ^ i) = 1
      rw [zero_pow hi, mul_zero, h0])
  simp only [pow_zero, mul_one] at key
  rw [hx'] at key
  exact key
