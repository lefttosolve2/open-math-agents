import OMAReductions.R_oeis_a072296_R1_H1_R1_H1_R1

namespace OMA.A072296_R1_H1_R1_H1_R1W

theorem pr {p B : ℕ} (h : 2 ≤ p ∧ p < B * B ∧ ∀ d < B, 2 ≤ d → d < p → p % d ≠ 0) : p.Prime := by
  obtain ⟨h1, h2, h3⟩ := h
  by_contra hp
  have hm := Nat.minFac_prime (show p ≠ 1 by omega)
  have hs := Nat.minFac_sq_le_self (by omega) hp
  have : p.minFac < B := by nlinarith
  have := hm.two_le
  exact h3 _ ‹_› this (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

/-- Two-prime witnesses `(p, q)`. -/
def W : List (ℕ × ℕ) := [(5,61),(5,67),(5,73),(5,79),(7,83),(7,89),(5,97),(5,103),(5,109),(7,113),(13,113),(5,127),(7,131),(5,139),(11,139),(5,151),(5,157),(5,163),(7,167),(7,173),(5,181),(11,181),(5,193),(5,199),(11,199)]

end OMA.A072296_R1_H1_R1_H1_R1W

open OMA.A072296_R1_H1_R1_H1_R1W in
set_option synthInstance.maxSize 2048 in
theorem OMA.solution : OMA.R_oeis_a072296_R1_H1_R1_H1_R1.H1 := by
  have h : ∀ n < 211, 60 < n → n % 6 = 0 → ∃ x ∈ W, (fun p q : ℕ => p + q = n ∧ (2 ≤ p ∧ p < 24 * 24 ∧ ∀ d < 24, 2 ≤ d → d < p → p % d ≠ 0) ∧ (2 ≤ q ∧ q < 24 * 24 ∧ ∀ d < 24, 2 ≤ d → d < q → q % d ≠ 0)) x.1 x.2 := by
    decide +kernel
  intro n a b c
  obtain ⟨⟨p, q⟩, -, e, hp, hq⟩ := h n (by omega) a c
  exact ⟨p, q, pr hp, pr hq, e⟩
