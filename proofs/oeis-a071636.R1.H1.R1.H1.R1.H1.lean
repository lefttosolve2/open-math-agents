import OMAReductions.R_oeis_a071636_R1_H1_R1_H1_R1

namespace OMA.A071636_R1_H1_R1_H1_R1W

theorem pr {p B : ℕ} (h : 2 ≤ p ∧ p < B * B ∧ ∀ d < B, 2 ≤ d → d < p → p % d ≠ 0) : p.Prime := by
  obtain ⟨h1, h2, h3⟩ := h
  by_contra hp
  have hm := Nat.minFac_prime (show p ≠ 1 by omega)
  have hs := Nat.minFac_sq_le_self (by omega) hp
  have : p.minFac < B := by nlinarith
  have := hm.two_le
  exact h3 _ ‹_› this (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

/-- Two-prime witnesses `(p, q)`. -/
def W : List (ℕ × ℕ) := [(37,277),(61,277),(13,349),(13,373),(13,397),(13,421)]

end OMA.A071636_R1_H1_R1_H1_R1W

open OMA.A071636_R1_H1_R1_H1_R1W in
set_option synthInstance.maxSize 2048 in
theorem OMA.solution : OMA.R_oeis_a071636_R1_H1_R1_H1_R1.H1 := by
  have h : ∀ n < 451, 300 < n → n % 24 = 2 → ∃ x ∈ W, (fun p q : ℕ => p % 24 = 13 ∧ q % 24 = 13 ∧ p + q = n ∧ (2 ≤ p ∧ p < 24 * 24 ∧ ∀ d < 24, 2 ≤ d → d < p → p % d ≠ 0) ∧ (2 ≤ q ∧ q < 24 * 24 ∧ ∀ d < 24, 2 ≤ d → d < q → q % d ≠ 0)) x.1 x.2 := by
    decide +kernel
  intro n a b c
  obtain ⟨⟨p, q⟩, -, h1, h2, e, hp, hq⟩ := h n (by omega) a c
  exact ⟨p, q, pr hp, pr hq, h1, h2, e⟩
