import OMAReductions.R_oeis_a072296_R1_H1_R1_H2_R1

namespace OMA.A072296_R1_H1_R1_H2_R1W

theorem pr {p B : ℕ} (h : 2 ≤ p ∧ p < B * B ∧ ∀ d < B, 2 ≤ d → d < p → p % d ≠ 0) : p.Prime := by
  obtain ⟨h1, h2, h3⟩ := h
  by_contra hp
  have hm := Nat.minFac_prime (show p ≠ 1 by omega)
  have hs := Nat.minFac_sq_le_self (by omega) hp
  have : p.minFac < B := by nlinarith
  have := hm.two_le
  exact h3 _ ‹_› this (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

/-- Two-prime witnesses `(p, q)`. -/
def W : List (ℕ × ℕ) := [(3,59),(3,61),(7,61),(3,67),(3,71),(3,73),(7,73),(3,79),(3,83),(5,83),(3,89),(5,89),(19,79),(3,97),(3,101),(3,103),(3,107),(3,109),(3,113),(5,113),(13,109),(11,113),(19,109),(3,127),(3,131),(5,131),(3,137),(3,139),(7,139),(11,137),(3,149),(3,151),(7,151),(3,157),(7,157),(3,163),(3,167),(5,167),(3,173),(5,173),(3,179),(3,181),(7,181),(11,179),(3,191),(3,193),(3,197),(3,199),(7,199),(11,197)]

end OMA.A072296_R1_H1_R1_H2_R1W

open OMA.A072296_R1_H1_R1_H2_R1W in
set_option synthInstance.maxSize 2048 in
theorem OMA.solution : OMA.R_oeis_a072296_R1_H1_R1_H2_R1.H1 := by
  have h : ∀ n < 211, 60 < n → (n % 6 = 2 ∨ n % 6 = 4) → ∃ x ∈ W, (fun p q : ℕ => p + q = n ∧ (2 ≤ p ∧ p < 24 * 24 ∧ ∀ d < 24, 2 ≤ d → d < p → p % d ≠ 0) ∧ (2 ≤ q ∧ q < 24 * 24 ∧ ∀ d < 24, 2 ≤ d → d < q → q % d ≠ 0)) x.1 x.2 := by
    decide +kernel
  intro n a b c
  obtain ⟨⟨p, q⟩, -, e, hp, hq⟩ := h n (by omega) a c
  exact ⟨p, q, pr hp, pr hq, e⟩
