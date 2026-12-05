import OMAStatements.S_oeis_a319528
import Mathlib

/-! OEIS A319528. If `7 ∤ n`, multiplicativity and `σ(7) = 8` give `σ(7n) = 8 σ(n)`. If `7 ∣ n`,
write `n = 7^(j+1) m` with `7 ∤ m`; then `σ(7n) = (7 σ(7^(j+1)) + 1) σ(m)`, so equality would force
`σ(7^(j+1)) = 1`, but `σ(7^(j+1)) = 7 σ(7^j) + 1 ≥ 8`. Same argument as the proof this replaces,
with the bookkeeping shortened. -/

open ArithmeticFunction

lemma OMA.s (k : ℕ) : sigma 1 (7 ^ (k + 1)) = 7 * sigma 1 (7 ^ k) + 1 := by
  rw [sigma_one_apply_prime_pow (by norm_num), sigma_one_apply_prime_pow (by norm_num),
    Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_comm]

lemma OMA.t : sigma 1 7 = 8 := by
  simpa using OMA.s 0

theorem OMA.solution : type_of% @OMA.S_oeis_a319528.main := by
  intro n hn
  constructor
  · intro h h7
    obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 7 (by norm_num)
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    have he : e ≠ 0 := by
      rintro rfl; simp at h7; exact hm h7
    have c : ∀ j, Nat.Coprime (7 ^ j) m := fun j =>
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hm)
    rw [show 7 * (7 ^ e * m) = 7 ^ (e + 1) * m by ring,
      isMultiplicative_sigma.map_mul_of_coprime (c _),
      isMultiplicative_sigma.map_mul_of_coprime (c _), OMA.s, ← mul_assoc] at h
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    have := Nat.eq_of_mul_eq_mul_right (sigma_pos_iff.mpr (Nat.pos_of_ne_zero hm0)) h.symm
    have := OMA.s j
    have : 0 < sigma 1 (7 ^ j) := sigma_pos_iff.mpr (by positivity)
    omega
  · intro h7
    rw [isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h7), OMA.t]
