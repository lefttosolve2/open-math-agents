import Mathlib

/-!
# A system of linear equations with linear constraints

Source: https://mathoverflow.net/questions/27451
Credit: @jaredwilder

READING CHOICES:
- P_i is an arbitrary set of proteins, r_i is an observed peptide ratio,
  and the two unknown abundance vectors take values in [0,1].
- The experimentally interpreted ratio is only defined when each observed
  peptide denominator sum is positive. This is the necessary condition
  omitted from the source's proposed homogeneous linear system.
- The first claim establishes equivalence of the original peptide-ratio
  observations and the proposed linear constraints with this positivity.
- The second claim shows the underdetermination relevant to the asker's
  actual goal: two distinct protein-specific ratio vectors can produce
  the same complete peptide observations, with legal abundances. Therefore
  the per-protein ratios cannot always be uniquely reconstructed.
- The non-identifiability clause gives an existential counterexample to
  universal recovery; it does not assert failure for every design P_i.
-/
namespace OMA.S_mo_27451

def bounded {n : ℕ} (x y : Fin n → ℝ) : Prop :=
  ∀ p, 0 ≤ x p ∧ x p ≤ 1 ∧ 0 ≤ y p ∧ y p ≤ 1

def measured {n m : ℕ} (P : Fin m → Finset (Fin n)) (r : Fin m → ℝ)
    (x y : Fin n → ℝ) : Prop :=
  ∀ i, 0 < (∑ p ∈ P i, y p) ∧
    (∑ p ∈ P i, x p) / (∑ p ∈ P i, y p) = r i

def linearized {n m : ℕ} (P : Fin m → Finset (Fin n)) (r : Fin m → ℝ)
    (x y : Fin n → ℝ) : Prop :=
  ∀ i, 0 < (∑ p ∈ P i, y p) ∧
    (∑ p ∈ P i, x p) - r i * (∑ p ∈ P i, y p) = 0

theorem main :
    (∀ (n m : ℕ) (P : Fin m → Finset (Fin n)) (r : Fin m → ℝ)
      (x y : Fin n → ℝ),
      bounded x y →
      (measured P r x y ↔ linearized P r x y)) ∧
    (∃ (n m : ℕ) (P : Fin m → Finset (Fin n)) (r : Fin m → ℝ)
      (x₁ y₁ x₂ y₂ : Fin n → ℝ) (p : Fin n),
      bounded x₁ y₁ ∧ bounded x₂ y₂ ∧
      measured P r x₁ y₁ ∧ measured P r x₂ y₂ ∧
      0 < y₁ p ∧ 0 < y₂ p ∧ x₁ p / y₁ p ≠ x₂ p / y₂ p) := by
  sorry

end OMA.S_mo_27451
