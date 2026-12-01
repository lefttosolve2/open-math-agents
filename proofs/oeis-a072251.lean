import OMAStatements.S_oeis_a072251

namespace OMA.A072251Aux

theorem dvd_expr (n : ℕ) : (3 : ℤ) ∣ (23 - 6 * (n : ℤ)) * 2 ^ (2 * n + 1) - 1 := by
  obtain ⟨k, hk⟩ : (4 : ℤ) - 1 ∣ (4 : ℤ) ^ n - 1 ^ n := sub_dvd_pow_sub_pow _ _ _
  have h4 : (2 : ℤ) ^ (2 * n + 1) = 2 * 4 ^ n := by
    rw [pow_succ, pow_mul]; norm_num; ring
  have h4' : (4 : ℤ) ^ n = 1 + 3 * k := by
    rw [one_pow] at hk; linarith
  refine ⟨(23 - 6 * (n : ℤ)) * 2 * k + 15 - 4 * n, ?_⟩
  rw [h4, h4']; ring

end OMA.A072251Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a072251.main := by
  intro n
  unfold OMA.S_oeis_a072251.a
  rw [Int.mul_ediv_cancel' (OMA.A072251Aux.dvd_expr n)]
  ring
