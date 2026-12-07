import OMAReductions.R_oeis_a295424_R1_H2_R1

namespace OMA.A295424

theorem pr {p B : ℕ} (h : 2 ≤ p ∧ p < B * B ∧ ∀ d < B, 2 ≤ d → d < p → p % d ≠ 0) : p.Prime := by
  obtain ⟨h1, h2, h3⟩ := h
  by_contra hp
  have hm := Nat.minFac_prime (show p ≠ 1 by omega)
  have hs := Nat.minFac_sq_le_self (by omega) hp
  have : p.minFac < B := by nlinarith
  have := hm.two_le
  exact h3 _ ‹_› this (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

/-- For each even `602 ≤ n ≤ 750`: primes `p + q = n` and a twin `r` of `p`. -/
def W : List (ℕ × ℕ × ℕ) := [(3,599,5),(3,601,5),(5,601,7),(7,601,5),(3,607,5),(5,607,7),(7,607,5),(3,613,5),(5,613,7),(3,617,5),(3,619,5),(5,619,7),(7,619,5),(11,617,13),(11,619,13),(13,619,11),(3,631,5),(5,631,7),(7,631,5),(41,599,43),(11,631,13),(3,641,5),(3,643,5),(5,643,7),(3,647,5),(5,647,7),(7,647,5),(3,653,5),(5,653,7),(7,653,5),(3,659,5),(3,661,5),(5,661,7),(7,661,5),(11,659,13),(11,661,13),(13,661,11),(3,673,5),(5,673,7),(3,677,5),(5,677,7),(7,677,5),(3,683,5),(5,683,7),(7,683,5),(19,673,17),(3,691,5),(5,691,7),(7,691,5),(17,683,19),(11,691,13),(3,701,5),(5,701,7),(7,701,5),(19,691,17),(3,709,5),(5,709,7),(7,709,5),(17,701,19),(11,709,13),(3,719,5),(5,719,7),(7,719,5),(19,709,17),(3,727,5),(5,727,7),(7,727,5),(3,733,5),(5,733,7),(7,733,5),(3,739,5),(5,739,7),(3,743,5),(5,743,7),(7,743,5)]

end OMA.A295424

open OMA.A295424 in
set_option synthInstance.maxSize 2048 in
theorem OMA.solution : OMA.R_oeis_a295424_R1_H2_R1.H1 := by
  have h : ∀ n < 751, 600 < n → n % 2 = 0 → ∃ x ∈ W, (fun p q r : ℕ => p + q = n ∧
      (r + 2 = p ∨ p + 2 = r) ∧ (2 ≤ p ∧ p < 28 * 28 ∧ ∀ d < 28, 2 ≤ d → d < p → p % d ≠ 0) ∧ (2 ≤ q ∧ q < 28 * 28 ∧ ∀ d < 28, 2 ≤ d → d < q → q % d ≠ 0) ∧ (2 ≤ r ∧ r < 28 * 28 ∧ ∀ d < 28, 2 ≤ d → d < r → r % d ≠ 0)) x.1 x.2.1 x.2.2 := by
    decide +kernel
  intro n a b c _
  obtain ⟨⟨p, q, r⟩, -, e, t, hp, hq, hr⟩ := h n (by omega) a (Nat.even_iff.1 c)
  exact ⟨p, q, pr hp, pr hq, e, r, pr hr, t⟩
