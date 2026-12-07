import OMAReductions.R_oeis_a241535_R1_H2_R1

namespace OMA.A241535

theorem pr {p B : ℕ} (h : 2 ≤ p ∧ p < B * B ∧ ∀ d < B, 2 ≤ d → d < p → p % d ≠ 0) : p.Prime := by
  obtain ⟨h1, h2, h3⟩ := h
  by_contra hp
  have hm := Nat.minFac_prime (show p ≠ 1 by omega)
  have hs := Nat.minFac_sq_le_self (by omega) hp
  have : p.minFac < B := by nlinarith
  have := hm.two_le
  exact h3 _ ‹_› this (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

/-- For each even `602 ≤ n ≤ 750`, primes with `n = p₁ q₁ + p₂ q₂`. -/
def W : List (ℕ × ℕ × ℕ × ℕ) := [(3,7,7,83),(3,5,19,31),(3,3,3,199),(2,11,2,293),(3,7,19,31),(3,5,3,199),(5,5,19,31),(5,5,3,197),(2,2,2,307),(2,3,2,307),(5,5,3,199),(2,5,2,307),(2,2,2,311),(2,3,2,311),(2,2,2,313),(2,3,2,313),(3,17,11,53),(2,5,2,313),(2,2,2,317),(2,3,2,317),(3,3,3,211),(3,3,5,127),(5,7,13,47),(2,7,2,317),(3,5,5,127),(2,13,2,313),(3,7,3,211),(3,7,5,127),(3,3,11,59),(5,5,5,127),(3,11,17,37),(3,3,5,131),(2,2,2,331),(2,3,2,331),(3,5,5,131),(2,5,2,331),(5,5,11,59),(3,3,23,29),(2,2,2,337),(2,3,2,337),(3,5,23,29),(2,5,2,337),(3,5,11,61),(3,3,7,97),(3,3,3,227),(3,7,11,61),(3,3,5,137),(3,3,3,229),(2,2,2,347),(2,3,2,347),(2,2,2,349),(2,3,2,349),(3,3,17,41),(3,3,3,233),(2,2,2,353),(2,3,2,353),(3,5,3,233),(3,3,7,101),(3,5,19,37),(2,7,2,353),(2,2,2,359),(2,3,2,359),(3,3,3,239),(2,5,2,359),(3,3,7,103),(3,3,3,241),(3,7,23,31),(3,5,7,103),(2,2,2,367),(2,3,2,367),(3,7,7,103),(2,5,2,367),(3,3,11,67),(2,7,2,367),(2,2,2,373)]

end OMA.A241535

open OMA.A241535 OMA.S_oeis_a241535 in
set_option synthInstance.maxSize 2048 in
theorem OMA.solution : OMA.R_oeis_a241535_R1_H2_R1.H1 := by
  have hW : ∀ x ∈ W, ∀ a ∈ [x.1, x.2.1, x.2.2.1, x.2.2.2], (2 ≤ a ∧ a < 28 * 28 ∧ ∀ d < 28, 2 ≤ d → d < a → a % d ≠ 0) := by decide +kernel
  have h : ∀ n < 751, 600 < n → n % 2 = 0 → ∃ x ∈ W, n = x.1 * x.2.1 + x.2.2.1 * x.2.2.2 := by
    decide +kernel
  intro n a b _ c _
  obtain ⟨⟨p, q, r, s⟩, hx, e⟩ := h n (by omega) a (Nat.even_iff.1 c)
  have := hW _ hx
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at this
  exact ⟨p * q, r * s, ⟨p, q, pr this.1, pr this.2.1, rfl⟩, ⟨r, s, pr this.2.2.1, pr this.2.2.2, rfl⟩, e⟩
