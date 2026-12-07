import OMAReductions.R_oeis_a014092_R1_H2_R1

namespace OMA.A014092

theorem pr {p B : ℕ} (h : 2 ≤ p ∧ p < B * B ∧ ∀ d < B, 2 ≤ d → d < p → p % d ≠ 0) : p.Prime := by
  obtain ⟨h1, h2, h3⟩ := h
  by_contra hp
  have hm := Nat.minFac_prime (show p ≠ 1 by omega)
  have hs := Nat.minFac_sq_le_self (by omega) hp
  have : p.minFac < B := by nlinarith
  have := hm.two_le
  exact h3 _ ‹_› this (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

/-- The primes below 551. -/
def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547]

end OMA.A014092

open OMA.A014092 OMA.S_oeis_a014092 in
set_option synthInstance.maxSize 2048 in
theorem OMA.solution : OMA.R_oeis_a014092_R1_H2_R1.H1 := by
  have hL : ∀ p ∈ L, (2 ≤ p ∧ p < 24 * 24 ∧ ∀ d < 24, 2 ≤ d → d < p → p % d ≠ 0) := by decide +kernel
  have h : ∀ n < 551, 400 < n → n % 2 = 0 → ∃ p ∈ L, n - p ∈ L ∧ p ≤ n := by decide +kernel
  intro n a b hn
  rw [Nat.odd_iff]
  by_contra ho
  obtain ⟨p, hp, hq, hle⟩ := h n (by omega) a (by omega)
  exact hn p (n - p) (pr (hL p hp)) (pr (hL _ hq)) (by omega)
