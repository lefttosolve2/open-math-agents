import OMAStatements.S_mo_129138
import Mathlib

-- Proof against a statement another account has sent (pull request 146709); not merged yet.

theorem OMA.solution : type_of% @OMA.S_mo_129138.main := by
  have hne : ∀ z : ℂ, ‖z‖ < 1 → 1 - z ≠ 0 := by
    intro z hz h
    have : z = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hz
    exact lt_irrefl _ hz
  refine ⟨fun z hz => ?_, fun z w hz hw h => ?_⟩
  · have hs : ∀ n : ℕ, z ^ (n + 1) = z * z ^ n := fun n => by ring
    simp_rw [hs]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hz, div_eq_mul_inv]
  · have h1 := hne z hz
    have h2 := hne w hw
    rw [div_eq_div_iff h1 h2] at h
    linear_combination h
