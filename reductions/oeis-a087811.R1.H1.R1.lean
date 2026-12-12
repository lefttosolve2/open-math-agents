import OMAReductions.R_oeis_a087811_R1
import Mathlib
namespace OMA.R_oeis_a087811_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, n ≤ 200 → 1 < n → ∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2
def H2 : Prop := ∀ n : ℕ, n ≤ 200 → 1 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)
theorem main : H1 → H2 → OMA.R_oeis_a087811_R1.H1 := by
  intro h1 h2 n h200 h1n
  exact ⟨h1 n h200 h1n, h2 n h200 h1n⟩
end OMA.R_oeis_a087811_R1_H1_R1
