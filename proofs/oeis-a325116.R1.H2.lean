import OMAReductions.R_oeis_a325116_R1

-- Step oeis-a325116.R1.H2: hypothesis H2 of reduction oeis-a325116.R1
-- Credit: @MMace31
-- H2 := ∀ n ∈ runLengths 24, n ≤ 15
-- Among 16 consecutive integers m, ..., m+15 one equals 16q+8, so the even number 2(16q+8)
-- equals 2^4 * (2q+1). Its number of divisors is 5 * d(2q+1), never 24.

theorem OMA.solution : OMA.R_oeis_a325116_R1.H2 := by
  intro n hn
  by_contra hlt
  obtain ⟨m, -, h⟩ := hn
  obtain ⟨i, hi, q, hq⟩ : ∃ i, i < 16 ∧ ∃ q, m + i = 16 * q + 8 :=
    ⟨(24 - m % 16) % 16, by omega, (m + (24 - m % 16) % 16) / 16, by omega⟩
  have hd := h i (by omega)
  have h2 : 2 * (m + i) = 2 ^ 4 * (2 * q + 1) := by rw [hq]; ring
  have hc : Nat.Coprime (2 ^ 4) (2 * q + 1) := by
    rw [Nat.coprime_pow_left_iff (by norm_num)]
    exact Nat.coprime_two_left.2 (odd_two_mul_add_one q)
  rw [h2, Nat.Coprime.card_divisors_mul hc, Nat.divisors_prime_pow Nat.prime_two] at hd
  simp only [Finset.card_map, Finset.card_range] at hd
  omega
