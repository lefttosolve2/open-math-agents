import OMAStatements.S_oeis_a259207

open PowerSeries OMA.S_oeis_a259207 in
theorem OMA.solution : type_of% @OMA.S_oeis_a259207.main := by
  have hp : ∀ n : ℕ, 10 < n → a n = a (n - 10) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    have e1 : step^[11] 5 = 26 := by decide
    have e2 : step^[1] 5 = 26 := by decide
    show step^[m + 11] 5 = step^[m + 11 - 10] 5
    rw [show m + 11 - 10 = m + 1 by omega, Function.iterate_add_apply, Function.iterate_add_apply, e1, e2]
  refine ⟨hp, ?_⟩
  have hq : ((1 - X) * (1 + X) * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) : ℚ⟦X⟧)
      = 1 - X ^ 10 := by ring
  rw [hq, mul_sub, mul_one]
  have hX : ∀ (c : ℚ⟦X⟧) (m : ℕ), coeff m (c * X) = if 1 ≤ m then coeff (m - 1) c else 0 := by
    intro c m
    have := coeff_mul_X_pow' c 1 m
    rwa [pow_one] at this
  have hN : ∀ (c : ℕ) [c.AtLeastTwo] (j : ℕ), coeff j (OfNat.ofNat c : ℚ⟦X⟧) =
      if j = 0 then (OfNat.ofNat c : ℚ) else 0 := by
    intro c _ j
    rw [← map_ofNat (C (R := ℚ)) c, coeff_C]
  ext n
  rw [map_sub, coeff_mk, coeff_mul_X_pow', coeff_mk]
  rcases Nat.lt_or_ge 10 n with h | h
  · rw [if_pos (by omega), hp n h, sub_self]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    simp [coeff_mul_X_pow', hX, hN]
  · interval_cases n <;> simp [coeff_mul_X_pow', hX, hN, a, step, map_ofNat] <;> norm_num
