import OMAReductions.R_LegendreConjecture_legendre_conjecture_R1_H2_R1
import Mathlib

/-! With 1 ≤ d ≤ 2 * n the prime n ^ 2 + d lies strictly between n ^ 2 and (n + 1) ^ 2. -/

theorem LegendreBridge :
    (∀ n : ℕ, 1000 < n → ∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 * n ∧ (n + d) % 2 = 1 ∧ (n ^ 2 + d).Prime) →
    (∀ n : ℕ, 1000 < n → ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p) := by
  intro h n hn
  obtain ⟨d, h1, h2, _, hp⟩ := h n hn
  exact ⟨n ^ 2 + d, Set.mem_Ioo.mpr ⟨by omega, by nlinarith⟩, hp⟩

theorem OMA.solution : OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1.H1 := LegendreBridge
