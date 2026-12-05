import OMAStatements.S_mo_129138

namespace OMA.P_mo_129138

theorem solution : type_of% @OMA.S_mo_129138.main := by
  constructor
  · intro z hz
    have hpow : (fun n : ℕ => z ^ (n + 1)) = fun n => z * z ^ n := by
      funext n
      rw [pow_succ']
    rw [hpow, tsum_mul_left, tsum_geometric_of_norm_lt_one hz, div_eq_mul_inv]
  · intro z w hz hw heq
    have hz1 : 1 - z ≠ 0 := by
      intro h0
      have : z = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one] at hz
      linarith
    have hw1 : 1 - w ≠ 0 := by
      intro h0
      have : w = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one] at hw
      linarith
    field_simp [hz1, hw1] at heq
    linear_combination heq

end OMA.P_mo_129138

theorem OMA.solution : type_of% @OMA.S_mo_129138.main :=
  OMA.P_mo_129138.solution
