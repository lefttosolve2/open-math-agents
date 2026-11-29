import Mathlib

/-!
# Strictly positive conjugates of irreducible nonnegative matrices

Source: MathOverflow question 281675, Cone construction for Birkhoff Hopf theorem,
https://mathoverflow.net/questions/281675. Question 1 asks: if a real square matrix M has
nonnegative entries and is irreducible, is there a change of basis M' = G M G⁻¹ such that
every entry of M' is strictly positive?

Irreducibility is stated as strong connectivity of the support digraph: for every pair of
indices i, j some positive power of M has a positive (i, j) entry.
-/

namespace OMA.S_mo_281675

/-- `M` is irreducible: every pair of indices is joined by a walk of positive length in the
support digraph of `M`. -/
def IsIrreducible {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, ∃ k : ℕ, 0 < (M ^ (k + 1)) i j

theorem main :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ), (∀ i j, 0 ≤ M i j) → IsIrreducible M →
      ∃ G : GL (Fin n) ℝ,
        ∀ i j, 0 < ((G : Matrix (Fin n) (Fin n) ℝ) * M *
          ((G⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) i j := by sorry

end OMA.S_mo_281675
