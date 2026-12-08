import OMAReductions.R_oeis_a087319_R1

/-! `tau 27 = 4` and `tau 45 = 6`, and for `k = 0` the number `n ^ 0 + 1 = 2` has two divisors.

For `n = 27` and `k ≥ 1`: `3 ^ k = 2 t + 1` with `t ≥ 1`, so
`27 ^ k + 1 = 2 (t + 1) (4 t ^ 2 + 2 t + 1)`. With `m = t + 1` and `c = 4 t ^ 2 + 2 t + 1`
(`2 ≤ m < c`) the numbers `1 < 2 < 2 m < 2 c < 2 m c` are five divisors, so `tau ≥ 5`.

For `n = 45` and `k ≥ 1`: `45 ^ k + 1 ≡ 2 (mod 4)` and `≡ 1 (mod 3)`, so `45 ^ k + 1 = 2 M`
with `M` odd and `M ≡ 2 (mod 3)`. Then `tau (2 M) = 2 tau M`, and `tau M = 3` is impossible:
take a prime `p ∣ M`, `M = p q`. If `q = 1` then `tau M = 2`; if `q = p` then `M = p ^ 2` is not
`2 (mod 3)`; otherwise `1, p, q, M` are four distinct divisors. -/

namespace OMA.Sol_oeis_a087319_R1_H1
open OMA.S_oeis_a087319

/-- With `2 ≤ m < c`, the number `2 m c` has at least five divisors. -/
theorem five_le (m c : ℕ) (hm : 2 ≤ m) (hmc : m < c) :
    5 ≤ (Nat.divisors (2 * m * c)).card := by
  obtain ⟨P, hP⟩ : ∃ P, P = m * c := ⟨_, rfl⟩
  have hcP : 2 * c ≤ P := by rw [hP]; nlinarith
  have hN : 2 * m * c = 2 * P := by rw [hP, mul_assoc]
  have hP0 : 2 * P ≠ 0 := by omega
  have hsub : ({1, 2, 2 * m, 2 * c, 2 * P} : Finset ℕ) ⊆ Nat.divisors (2 * m * c) := by
    intro d hd
    rw [hN, Nat.mem_divisors]
    refine ⟨?_, hP0⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with h | h | h | h | h <;> rw [h]
    · exact one_dvd _
    · exact Dvd.intro P rfl
    · exact ⟨c, by rw [hP]; ring⟩
    · exact ⟨m, by rw [hP]; ring⟩
  have hcard : ({1, 2, 2 * m, 2 * c, 2 * P} : Finset ℕ).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair]
    all_goals (try simp only [Finset.mem_insert, Finset.mem_singleton])
    all_goals omega
  have := Finset.card_le_card hsub
  omega

theorem case27 (k : ℕ) : tau (27 ^ k + 1) ≠ tau 27 := by
  have h27 : tau 27 = 4 := by decide
  rw [h27]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · decide
  · have hodd : Odd (3 ^ k) := Odd.pow ⟨1, rfl⟩
    obtain ⟨t, ht⟩ := hodd
    have h3 : 3 ^ 1 ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    rw [pow_one] at h3
    have ht1 : 1 ≤ t := by omega
    have e27 : (27 : ℕ) ^ k = (3 ^ k) ^ 3 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hN : 27 ^ k + 1 = 2 * (t + 1) * (4 * t ^ 2 + 2 * t + 1) := by
      rw [e27, ht]; ring
    have h5 := five_le (t + 1) (4 * t ^ 2 + 2 * t + 1) (by omega) (by nlinarith)
    unfold tau
    rw [hN]
    omega

/-- A number that is `2 (mod 3)` does not have exactly three divisors. -/
theorem tau_ne_three (M : ℕ) (hM : M % 3 = 2) : (Nat.divisors M).card ≠ 3 := by
  intro h3
  have hM1 : M ≠ 1 := by omega
  have hM0 : M ≠ 0 := by omega
  obtain ⟨p, hp, q, hq⟩ := Nat.exists_prime_and_dvd hM1
  have hp2 := hp.two_le
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hM0 hq
  rcases Nat.lt_or_ge q 2 with hq2 | hq2
  · have hq1 : q = 1 := by omega
    rw [hq1, mul_one] at hq
    rw [hq, Nat.Prime.divisors hp, Finset.card_pair (show 1 ≠ p by omega)] at h3
    omega
  · by_cases hpq : q = p
    · rw [hpq] at hq
      rw [hq] at hM
      rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h <;>
        rw [Nat.mul_mod, h] at hM <;> omega
    · have hpM : p < M := by rw [hq]; nlinarith
      have hqM : q < M := by rw [hq]; nlinarith
      have hsub : ({1, p, q, M} : Finset ℕ) ⊆ Nat.divisors M := by
        intro d hd
        rw [Nat.mem_divisors]
        refine ⟨?_, hM0⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with h | h | h | h <;> rw [h]
        · exact one_dvd _
        · exact ⟨q, hq⟩
        · exact ⟨p, by rw [hq, mul_comm]⟩
      have hcard : ({1, p, q, M} : Finset ℕ).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
        all_goals (try simp only [Finset.mem_insert, Finset.mem_singleton])
        all_goals omega
      have := Finset.card_le_card hsub
      omega

theorem case45 (k : ℕ) : tau (45 ^ k + 1) ≠ tau 45 := by
  have h45 : tau 45 = 6 := by decide
  rw [h45]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · decide
  · have h4 : 45 ^ k % 4 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have h3 : 3 ∣ 45 ^ k := dvd_pow (by norm_num) (by omega)
    obtain ⟨M, hM⟩ : ∃ M, 45 ^ k + 1 = 2 * M := ⟨(45 ^ k + 1) / 2, by omega⟩
    have hModd : Odd M := by
      rw [Nat.odd_iff]; omega
    have hM3 : M % 3 = 2 := by omega
    have h2 : (Nat.divisors 2).card = 2 := by decide
    have hne := tau_ne_three M hM3
    unfold tau
    rw [hM, Nat.Coprime.card_divisors_mul (Nat.coprime_two_left.mpr hModd), h2]
    omega

end OMA.Sol_oeis_a087319_R1_H1

open OMA.S_oeis_a087319 OMA.Sol_oeis_a087319_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a087319_R1.H1 := by
  intro n hn k
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl
  · exact case27 k
  · exact case45 k
