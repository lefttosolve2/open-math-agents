import OMAStatements.S_mse_1697145

-- Credit: @Oceanswave
/-! Direct proof of `mse-1697145`: Sierpiński covering system on `{3, 5, 7, 13, 19, 37, 73}` for `78557 + 140100870 j`. -/

theorem OMA.solution : type_of% @OMA.S_mse_1697145.main := by
  intro j
  refine ⟨⟨39278 + 70050435 * j, by dsimp only [OMA.S_mse_1697145.coefficient]; omega⟩, fun n => ?_⟩
  have hdiv : ∀ p d r : ℕ, 2 ≤ p → p ≤ 73 → p ∣ 140100870 →
      (2 : ZMod p) ^ d = 1 → (78557 : ZMod p) * (2 : ZMod p) ^ r + 1 = 0 →
      n % d = r → ¬ (OMA.S_mse_1697145.coefficient j * 2 ^ n + 1).Prime := by
    intro p d r hp2 hp73 hpd hd2 hr hmod
    have hdvd : p ∣ OMA.S_mse_1697145.coefficient j * 2 ^ n + 1 := by
      rw [← ZMod.natCast_eq_zero_iff, ← Nat.div_add_mod n d, hmod, pow_add, pow_mul]
      dsimp only [OMA.S_mse_1697145.coefficient]
      push_cast
      have h0 : (140100870 : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff 140100870 p).mpr hpd
      rw [h0, zero_mul, add_zero, hd2, one_pow, one_mul]; exact hr
    have hlt : p < OMA.S_mse_1697145.coefficient j * 2 ^ n + 1 := by
      dsimp only [OMA.S_mse_1697145.coefficient]; have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow; nlinarith
    exact Nat.not_prime_of_dvd_of_lt hdvd hp2 hlt
  have hcov : n % 2 = 0 ∨ n % 4 = 1 ∨ n % 3 = 1 ∨ n % 12 = 11 ∨ n % 18 = 15 ∨ n % 36 = 27 ∨ n % 9 = 3 := by omega
  rcases hcov with h | h | h | h | h | h | h
  · exact hdiv 3 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact hdiv 5 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact hdiv 7 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact hdiv 13 12 11 (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact hdiv 19 18 15 (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact hdiv 37 36 27 (by decide) (by decide) (by decide) (by decide) (by decide) h
  · exact hdiv 73 9 3 (by decide) (by decide) (by decide) (by decide) (by decide) h
