import Mathlib

/-!
# A finite classification test for maximal point groups

Source: https://mathoverflow.net/questions/392733 (Daniel Sebald)
Credit: @asternberg

The author confirms the ambient group is the full orthogonal group. We give
a uniform classification by finite systems of real polynomial conditions,
in particular in every dimension greater than four. It also gives a finite
code complete up to orthogonal conjugacy, with an explicit resolution.

For dimension d, try every list of at most B(d) distinct orthogonal matrices
forming a group. Keep it exactly when it passes the two tests below.
The first uses a single auxiliary real matrix X. The second runs through
lists with a specified finite upper bound. Both are finite real algebraic
tests when the candidate group is given by its list. In particular there
is no quantification over groups of unbounded order in the tests. The
grid additionally gives finite bins, each containing at most one conjugacy
class of retained groups. Different bins may give equivalent groups, a
question itself expressible by one orthogonal change of basis.
-/

namespace OMA.S_mo_392733

abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
abbrev O (d : ℕ) := Matrix.orthogonalGroup (Fin d) ℝ

def resolution (d : ℕ) : ℕ := 16 * (d+1)^2
abbrev Cell (d : ℕ) := Fin d → Fin d → Fin (2 * resolution d + 1)
def bound (d : ℕ) : ℕ := (2 * resolution d + 1) ^ (d*d)

noncomputable def cell {d : ℕ} (g : O d) : Cell d :=
  fun i j => ⟨min ⌊((g.val i j + 1) * (resolution d : ℝ))⌋₊ (2 * resolution d),
    Nat.lt_succ_of_le (min_le_right ..)⟩

def signature {d : ℕ} (G : Subgroup (O d)) : Set (Cell d) := cell '' (G : Set (O d))

def maximal {d : ℕ} (G : Subgroup (O d)) : Prop :=
  Finite G ∧ ∀ H : Subgroup (O d), Finite H → G ≤ H → H = G

def rigid {d : ℕ} (G : Subgroup (O d)) : Prop :=
  ∀ X : M d, star X = -X →
    (∀ g ∈ G, Commute X (g.val * X * star g.val)) → X = 0

def closedTable {d k : ℕ} (u : Fin k → O d) : Prop :=
  1 ∈ Set.range u ∧ (∀ i, (u i)⁻¹ ∈ Set.range u) ∧ ∀ i j, u i * u j ∈ Set.range u

def passes {d : ℕ} (G : Subgroup (O d)) : Prop :=
  Nat.card G ≤ bound d ∧ rigid G ∧
    ∀ k ≤ bound d, ∀ u : Fin k → O d, closedTable u →
      (G : Set (O d)) ⊆ Set.range u → Set.range u ⊆ (G : Set (O d))

def equivalent {d : ℕ} (G H : Subgroup (O d)) : Prop :=
  ∃ u : O d, ∀ g : O d, g ∈ G ↔ u * g * u⁻¹ ∈ H

theorem main : ∀ d : ℕ, 0 < d →
    (∀ G : Subgroup (O d), Finite G → (maximal G ↔ passes G)) ∧
    (∀ G H : Subgroup (O d), maximal G → maximal H →
      signature G = signature H → equivalent G H) ∧
    ∃ R : Finset (Subgroup (O d)), R.card ≤ 2 ^ bound d ∧
      (∀ G ∈ R, maximal G) ∧ ∀ G, maximal G → ∃ H ∈ R, equivalent G H := by
  sorry

end OMA.S_mo_392733
