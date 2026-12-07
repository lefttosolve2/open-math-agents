-- Credit: @longvvy
import OMAReductions.R_oeis_a171751_R1_H2_R1_H2_R1

/-!
# Proof of `oeis-a171751.R1.H2.R1.H2.R1.H1`

Verifies that for every `n` with `3001 ≤ n ≤ 3500`, there exists `k` with `1 ≤ k ≤ n`
such that `n * k + 1` is prime (OEIS A171751).

Each `n ∈ [3001, 3500]` is paired with its smallest witness `k ≤ 36`, giving primes
`n * k + 1 ≤ 115499 < 343 ^ 2`. Primality is certified inside the Lean kernel via a
proven-sound odd trial-division checker `noOddFactor` up to `343`.
-/

namespace OMA.P_oeis_a171751_R1_H2_R1_H2_R1_H1

private def witnesses : Array ℕ := #[
  10, 3, 2, 3, 2, 5, 6, 6, 4, 1, 32, 4, 24, 2, 8, 3, 8, 1, 12, 5, 2, 1, 2, 4, 4,
  2, 4, 4, 14, 3, 12, 5, 2, 3, 6, 1, 4, 6, 2, 1, 8, 3, 10, 2, 2, 7, 30, 1, 4, 2,
  6, 3, 12, 5, 22, 2, 20, 7, 8, 1, 6, 3, 4, 19, 2, 1, 4, 11, 4, 4, 2, 4, 6, 8, 2,
  6, 24, 1, 24, 3, 2, 1, 12, 7, 10, 2, 6, 1, 18, 5, 10, 3, 4, 3, 14, 7, 6, 2, 2, 4,
  2, 4, 4, 14, 2, 3, 14, 1, 4, 2, 8, 3, 6, 2, 6, 3, 26, 1, 8, 1, 16, 8, 2, 4, 12,
  6, 10, 2, 4, 3, 2, 3, 16, 2, 2, 1, 8, 2, 10, 3, 12, 4, 2, 3, 16, 3, 4, 7, 2, 2,
  10, 5, 4, 3, 2, 7, 16, 2, 4, 4, 2, 1, 4, 2, 8, 1, 36, 1, 30, 3, 2, 4, 26, 4, 6,
  2, 10, 4, 2, 1, 6, 3, 2, 9, 18, 1, 16, 11, 2, 1, 30, 8, 12, 2, 4, 13, 6, 2, 10, 3,
  6, 1, 6, 3, 4, 3, 4, 1, 8, 2, 6, 5, 2, 3, 20, 1, 16, 5, 10, 1, 12, 4, 4, 2, 2,
  3, 14, 1, 4, 6, 6, 3, 14, 2, 4, 2, 6, 4, 8, 2, 6, 9, 4, 3, 2, 3, 6, 6, 10, 1,
  6, 1, 10, 9, 6, 1, 6, 1, 4, 2, 10, 3, 12, 2, 12, 6, 6, 6, 8, 1, 22, 3, 2, 19, 2,
  2, 4, 14, 18, 4, 2, 5, 6, 2, 2, 3, 8, 2, 34, 2, 10, 6, 6, 3, 12, 5, 10, 1, 2, 1,
  16, 3, 2, 4, 14, 1, 4, 11, 2, 3, 6, 1, 30, 8, 6, 3, 14, 1, 10, 8, 6, 1, 12, 3, 12,
  2, 4, 1, 2, 1, 10, 5, 10, 4, 6, 2, 6, 5, 2, 15, 6, 1, 22, 2, 2, 1, 8, 5, 4, 2,
  2, 6, 12, 2, 4, 3, 6, 1, 2, 1, 16, 5, 12, 3, 8, 2, 4, 2, 4, 1, 18, 1, 24, 5, 10,
  7, 8, 4, 10, 2, 2, 21, 12, 4, 10, 3, 6, 1, 2, 1, 6, 3, 6, 4, 2, 2, 34, 6, 4, 7,
  2, 5, 4, 5, 6, 1, 6, 4, 18, 8, 2, 1, 2, 2, 18, 2, 4, 6, 18, 2, 10, 3, 4, 3, 6,
  8, 4, 2, 12, 4, 2, 1, 6, 2, 2, 10, 14, 5, 4, 3, 2, 10, 24, 3, 4, 5, 4, 1, 2, 7,
  6, 3, 2, 7, 2, 1, 4, 2, 8, 1, 8, 1, 10, 5, 10, 1, 8, 1, 4, 5, 26, 9, 2, 2, 4,
  3, 8, 4, 2, 2, 6, 11, 2, 3, 2, 3, 10, 2, 14, 1, 2, 3, 6, 5, 2, 7, 6, 1, 4, 2
]

private def noOddFactor (p d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if p < d * d then true
    else if p % d == 0 then false
    else noOddFactor p (d + 2) fuel

private theorem noOddFactor_sound (p : ℕ) :
    ∀ (fuel d : ℕ), d % 2 = 1 → p < (d + 2 * fuel) * (d + 2 * fuel) →
      noOddFactor p d fuel = true →
      ∀ m : ℕ, d ≤ m → m % 2 = 1 → m * m ≤ p → ¬ m ∣ p
  | 0, d, _, hbound, _, m, hdm, _, hm => by
      have h1 : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      simp only [Nat.mul_zero, Nat.add_zero] at hbound
      omega
  | fuel + 1, d, hodd, hbound, hok, m, hdm, hmodd, hm => by
      unfold noOddFactor at hok
      by_cases hlt : p < d * d
      · have h1 : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
        omega
      · rw [if_neg hlt] at hok
        by_cases hdvd : (p % d == 0) = true
        · rw [if_pos hdvd] at hok
          exact (Bool.false_ne_true hok).elim
        · rw [if_neg hdvd] at hok
          intro hdvd_m
          by_cases hmd : m = d
          · subst hmd
            have h0 : p % m = 0 := Nat.mod_eq_zero_of_dvd hdvd_m
            exact hdvd (by simp [h0])
          · have hdm2 : d + 2 ≤ m := by omega
            have hbound' : p < (d + 2 + 2 * fuel) * (d + 2 + 2 * fuel) := by
              have : d + 2 + 2 * fuel = d + 2 * (fuel + 1) := by omega
              rwa [this]
            exact noOddFactor_sound p fuel (d + 2) (by omega) hbound' hok m hdm2 hmodd hm hdvd_m

private def isPrimeFast (p : ℕ) : Bool :=
  decide (3 ≤ p ∧ p % 2 = 1 ∧ p < 117649) && noOddFactor p 3 170

private theorem prime_of_isPrimeFast {p : ℕ} (h : isPrimeFast p = true) : p.Prime := by
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp3, hpodd, hpbound⟩, hnofac⟩ := h
  by_contra hnp
  have hm_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hm_sq : p.minFac * p.minFac ≤ p := by
    simpa only [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hm_ne2 : p.minFac ≠ 2 := by
    rintro he
    rw [he] at hm_dvd
    omega
  have hm_odd : p.minFac % 2 = 1 := by
    rcases hm_prime.eq_two_or_odd with h2 | hodd
    · exact (hm_ne2 h2).elim
    · exact hodd
  have hm_ge3 : 3 ≤ p.minFac := by
    have := hm_prime.two_le
    omega
  exact noOddFactor_sound p 170 3 rfl (by omega) hnofac p.minFac hm_ge3 hm_odd hm_sq hm_dvd

private def checkIdx (i : ℕ) : Bool :=
  let n := 3001 + i
  let k := witnesses[i]!
  decide (1 ≤ k ∧ k ≤ n) && isPrimeFast (n * k + 1)

private theorem check_block (b : ℕ) (hb : b < 20) :
    (List.range 25).all (fun j => checkIdx (25 * b + j)) = true := by
  interval_cases b <;> decide +kernel

end OMA.P_oeis_a171751_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a171751_R1_H2_R1_H2_R1.H1 := by
  intro n _ _ hlo hhi
  let i := n - 3001
  have hi : i < 500 := by omega
  have hb : i / 25 < 20 := by omega
  have hj : i % 25 < 25 := Nat.mod_lt _ (by decide)
  have hok := List.all_eq_true.mp
    (OMA.P_oeis_a171751_R1_H2_R1_H2_R1_H1.check_block (i / 25) hb)
    (i % 25) (List.mem_range.mpr hj)
  have heq : 25 * (i / 25) + i % 25 = i := Nat.div_add_mod i 25
  rw [heq] at hok
  have hn : 3001 + i = n := by omega
  simp only [OMA.P_oeis_a171751_R1_H2_R1_H2_R1_H1.checkIdx, hn,
    Bool.and_eq_true, decide_eq_true_eq] at hok
  exact ⟨OMA.P_oeis_a171751_R1_H2_R1_H2_R1_H1.witnesses[i]!, hok.1.1, hok.1.2,
    OMA.P_oeis_a171751_R1_H2_R1_H2_R1_H1.prime_of_isPrimeFast hok.2⟩
