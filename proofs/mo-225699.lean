import OMAStatements.S_mo_225699

theorem OMA.solution : type_of% @OMA.S_mo_225699.main := by
  intro p hp h₇
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hodd
  have h₁ : ((p - 3) / 2) * 2 = p - 3 := by omega
  have h₂ : (p - 3) + 3 = p := by omega
  refine ⟨by simp only [one_pow, mul_one] <;> norm_num, by omega, ?_⟩
  calc
    (3 * 2 ^ ((p - 3) / 2) : ℤ) ^ 2 = 9 * 2 ^ (p - 3) := by
      rw [mul_pow, ← pow_mul, h₁] <;> norm_num
    _ = (2 : ℤ) ^ ((p - 3) + 3) + 2 ^ (p - 3) * 1 ^ p := by
      rw [pow_add, one_pow] <;> ring
    _ = _ := by rw [h₂]