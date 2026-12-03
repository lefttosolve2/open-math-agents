import OMAReductions.R_oeis_a290653_R1

/-!
# Barycentric coordinates for small perfect dissections

Normalize the outer triangle to the standard simplex. A signed relative side t
and a translation w act on barycentric coordinates by x ↦ t x + w. The three
nonnegative tests describe the closed tile, and their strict versions describe
its interior. The area identity fixes the sum of the squared relative lengths.

For each of the four remaining sizes the second statement contains only real
polynomial equalities and inequalities with rational coefficients, over finite
index types. No geometric uniformity or bound on the original integer sides is
assumed in passing to this finite list of real feasibility problems.
-/

namespace OMA.R_oeis_a290653_R1_H1_R1

open OMA.S_oeis_a290653

/-- A geometric dissection supplies normalized signed sizes and barycentric translations. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → HasPerfectDissection n → 5 ≤ n ∧
  ∃ (t : Fin n → ℝ) (w : Fin n → Fin 3 → ℝ),
    (∀ i, t i ≠ 0) ∧ Function.Injective t ∧ (∑ i, t i ^ 2) = 1 ∧
    (∀ i, (∑ j, w i j) = 1 - t i) ∧
    (∀ i j, 0 ≤ w i j ∧ 0 ≤ w i j + t i) ∧
    (∀ x : Fin 3 → ℝ, (∑ j, x j) = 1 → (∀ j, 0 ≤ x j) →
      ∃ i, ∀ j, 0 ≤ t i * (x j - w i j)) ∧
    (∀ i k, i ≠ k → ∀ x : Fin 3 → ℝ, (∑ j, x j) = 1 →
      (∀ j, 0 < t i * (x j - w i j)) → ¬ ∀ j, 0 < t k * (x j - w k j))

/-- Exclude the normalized real configurations at each remaining size. -/
def H2 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 8 → ¬ (∃ (t : Fin n → ℝ) (w : Fin n → Fin 3 → ℝ),
    (∀ i, t i ≠ 0) ∧ Function.Injective t ∧ (∑ i, t i ^ 2) = 1 ∧
    (∀ i, (∑ j, w i j) = 1 - t i) ∧
    (∀ i j, 0 ≤ w i j ∧ 0 ≤ w i j + t i) ∧
    (∀ x : Fin 3 → ℝ, (∑ j, x j) = 1 → (∀ j, 0 ≤ x j) →
      ∃ i, ∀ j, 0 ≤ t i * (x j - w i j)) ∧
    (∀ i k, i ≠ k → ∀ x : Fin 3 → ℝ, (∑ j, x j) = 1 →
      (∀ j, 0 < t i * (x j - w i j)) → ¬ ∀ j, 0 < t k * (x j - w k j)))

theorem main : H1 → H2 → OMA.R_oeis_a290653_R1.H1 := by
  intro normalize exclude n two eight dissection
  obtain ⟨five, configuration⟩ := normalize n two dissection
  exact exclude n five eight configuration

end OMA.R_oeis_a290653_R1_H1_R1
