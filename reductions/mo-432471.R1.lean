import OMAStatements.S_mo_432471

-- Reduction mo-432471.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_432471_R1

open OMA.S_mo_432471

def H1 : Prop := ∀ (n : ℕ) (p : Fin (n+1) → ℝ), Antitone p → (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
  (∀ k, 0 < k → 0 < mass p k)

def H2 : Prop := ∀ (n : ℕ) (p : Fin (n+1) → ℝ), entropy p 1 = -Real.log (p 0)

def H3 : Prop := ∀ (n : ℕ) (p : Fin (n+1) → ℝ), entropy p (n+1) = -(∑ i, p i * Real.log (p i))

def H4 : Prop := ∀ (n : ℕ) (p : Fin (n+1) → ℝ), (∀ k (q : Fin (n+1) → ℝ), (∀ i, i.val < k → p i = q i) → entropy p k = entropy q k)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_432471.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_432471_R1
