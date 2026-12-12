import OMAStatements.S_mo_225699

-- Credit: @Oceanswave
/-! Direct proof of `mo-225699`: explicit integer solutions to `x^2 = y^p + 2^r z^p` for prime `p ≥ 7`. -/

theorem OMA.solution : type_of% @OMA.S_mo_225699.main := by
  intro p hp h7
  refine ⟨⟨by omega, by rw [one_pow]; norm_num, by rw [one_pow]; norm_num⟩, by omega, ?_⟩
  rcases hp.odd_of_ne_two (by omega) with ⟨k, hk⟩
  have h1 : 2 * ((p - 3) / 2) = p - 3 := by omega
  rw [mul_pow, ← pow_mul, mul_comm ((p - 3) / 2) 2, h1, one_pow, mul_one,
    show (3 : ℤ) ^ 2 = 2 ^ 3 + 1 by norm_num, add_mul, one_mul, ← pow_add,
    show 3 + (p - 3) = p by omega]
