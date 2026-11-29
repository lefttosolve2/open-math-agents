import Mathlib

namespace OMA.S_oeis_a392107

/-- The primes modulo 3, indexed by their one-based prime ranks. -/
noncomputable def residue (i : ℕ) : ℕ := Nat.nth Nat.Prime (i - 1) % 3

/-- A binary word appears starting at the specified prime rank. -/
def appears (w : List ℕ) (pos : ℕ) : Prop :=
  ∀ i : Fin w.length, w[i] = residue (pos + i.val)

/-- Every positive starting position occurs infinitely often among
the first-occurrence positions of nonempty words over {1, 2}. -/
theorem main : ∀ pos : ℕ, 0 < pos → ∀ lengthBound : ℕ,
    ∃ w : List ℕ, lengthBound < w.length ∧ (∀ d ∈ w, d = 1 ∨ d = 2) ∧
      appears w pos ∧ ∀ earlier : ℕ, 0 < earlier → earlier < pos → ¬ appears w earlier := by
  sorry

end OMA.S_oeis_a392107
