import OMAStatements.S_mo_129138
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_129138.main := by
  refine ⟨?_, ?_⟩
  · intro z hz
    have hs : HasSum (fun n : ℕ => z ^ n) (1 - z)⁻¹ := hasSum_geometric_of_norm_lt_one hz
    have hs2 : HasSum (fun n : ℕ => z ^ (n + 1)) (z * (1 - z)⁻¹) := by
      have h := hs.mul_left z
      have he : (fun n : ℕ => z ^ (n + 1)) = fun n : ℕ => z * z ^ n := by
        funext n
        rw [pow_succ]
        ring
      rw [he]
      exact h
    rw [hs2.tsum_eq, div_eq_mul_inv]
  · intro z w hz hw h
    have hz1 : (1 : ℂ) - z ≠ 0 := by
      intro h0
      have hz' : z = 1 := by linear_combination -h0
      rw [hz'] at hz
      simp at hz
    have hw1 : (1 : ℂ) - w ≠ 0 := by
      intro h0
      have hw' : w = 1 := by linear_combination -h0
      rw [hw'] at hw
      simp at hw
    rw [div_eq_div_iff hz1 hw1] at h
    linear_combination h
