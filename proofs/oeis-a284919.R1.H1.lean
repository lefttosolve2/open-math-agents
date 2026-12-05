import OMAReductions.R_oeis_a284919_R1
import Mathlib

-- Step oeis-a284919.R1.H1: for every multiple E of 6 with 6 < E <= 900 an explicit prime p with E - p and E + p prime is checked by kernel trial division, so no such E lies in the sequence. Checked in 1 kernel chunks.

namespace OMAHelp_np
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, m => if n < m * m then true else if n % m = 0 then false else noDiv n f (m + 1)
lemma noDiv_spec (n : ℕ) : ∀ f m, noDiv n f m = true → n < (m + f) * (m + f) →
    ∀ d, m ≤ d → d * d ≤ n → ¬ d ∣ n := by
  intro f
  induction f with
  | zero =>
    intro m _ h d hd hdd _
    have : m * m ≤ d * d := Nat.mul_le_mul hd hd
    simp at h
    omega
  | succ f ih =>
    intro m hnd h d hd hdd hdvd
    simp only [noDiv] at hnd
    by_cases h1 : n < m * m
    · have : m * m ≤ d * d := Nat.mul_le_mul hd hd
      omega
    · rw [if_neg h1] at hnd
      by_cases h2 : n % m = 0
      · rw [if_pos h2] at hnd; exact Bool.noConfusion hnd
      · rw [if_neg h2] at hnd
        rcases Nat.eq_or_lt_of_le hd with h3 | h3
        · subst h3; exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (m + 1) hnd (by rw [show m + 1 + f = m + (f + 1) by omega]; exact h) d h3 hdd hdvd
def isP (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n n 2
lemma prime_of_isP {n : ℕ} (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hpr := Nat.minFac_prime (show n ≠ 1 by omega)
  refine noDiv_spec n n 2 h (by nlinarith) n.minFac hpr.two_le (by rw [← sq]; exact hsq) (Nat.minFac_dvd n)
lemma noDiv_of_prime {n : ℕ} (hp : n.Prime) : ∀ f m, 2 ≤ m → noDiv n f m = true := by
  intro f
  induction f with
  | zero => intro m _; rfl
  | succ f ih =>
    intro m hm
    simp only [noDiv]
    by_cases h1 : n < m * m
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : n % m = 0
      · exfalso
        have hmn : m < n := by nlinarith
        rcases hp.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero h2) with h | h <;> omega
      · rw [if_neg h2]; exact ih (m + 1) (by omega)
lemma isP_of_prime {n : ℕ} (hp : n.Prime) : isP n = true := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, noDiv_of_prime hp n 2 le_rfl⟩
lemma prime_iff_isP (n : ℕ) : n.Prime ↔ isP n = true := ⟨isP_of_prime, prime_of_isP⟩
end OMAHelp_np
namespace OMAHelp_np
lemma ext_range (Q : ℕ → Prop) (a C : ℕ) (h1 : ∀ n < a, Q n) (h2 : ∀ i < C, Q (a + i)) :
    ∀ n < a + C, Q n := by
  intro n hn
  by_cases h : n < a
  · exact h1 n h
  · have := h2 (n - a) (by omega)
    rwa [show a + (n - a) = n by omega] at this
end OMAHelp_np

namespace OMAHelp_np
def t0 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 43, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 41, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 59, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 67, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 41, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 41, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 41, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 43, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 61, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 43, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 53, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 19]
end OMAHelp_np

open OMAHelp_np OMA.S_oeis_a284919 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a284919_R1.H1 := by
  have r0 : ∀ n < 0, (fun n => 6 < n → n % 6 = 0 → t0.getD n 0 < n ∧ isP (t0.getD n 0) = true ∧ isP (n - t0.getD n 0) = true ∧ isP (n + t0.getD n 0) = true) n := fun n h => absurd h (by omega)
  have r1 := ext_range ((fun n => 6 < n → n % 6 = 0 → t0.getD n 0 < n ∧ isP (t0.getD n 0) = true ∧ isP (n - t0.getD n 0) = true ∧ isP (n + t0.getD n 0) = true)) 0 901 r0 (by decide +kernel)
  have key : ∀ n < 901, 6 < n → n % 6 = 0 → t0.getD n 0 < n ∧ isP (t0.getD n 0) = true ∧ isP (n - t0.getD n 0) = true ∧ isP (n + t0.getD n 0) = true := fun n hn => r1 n (by omega)
  intro E hE hs h0 h6
  obtain ⟨he, hn⟩ := hs
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  intro h3
  have h6' : E % 6 = 0 := by obtain ⟨k, rfl⟩ := he; omega
  obtain ⟨a, b, c, d⟩ := key E (by omega) (by omega) h6'
  exact hn ⟨_, prime_of_isP b, a, prime_of_isP c, prime_of_isP d⟩
