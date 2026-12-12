import Mathlib

/-!
# Exact prediction of finite-size inflections for the square lattice

Source https://mathoverflow.net/questions/294752 and the cited
Khatun, Dutta and Tarafdar study of the island-mainland transition.
Lozio

This addresses the separate final question asking for a mathematically
exact way to predict the inflection points. We use the mean Euler number
under independent site coloring on an L by L square with free boundary
and four-neighbor connectivity for both colors. The result characterizes
all inflections at every finite size. It also distinguishes the central
inflection from any additional reflected pair. The proposed limiting
locations of the latter pair are a different question.

An inflection is an interior point where the second derivative changes
sign strictly. A nonzero polynomial has isolated zeros, so this is
equivalent here to opposite signs at all sufficiently small symmetric
offsets. The identically zero second derivative has no such crossing.
-/

namespace OMA.S_mo_294752

open Polynomial Set Filter Topology

abbrev Site (L : ℕ) := Fin L × Fin L

/-- A horizontal or vertical run of occupied sites with no gap.
A run is a chain of nearest-neighbor steps, and every nearest-neighbor
step is a run. Their equivalence closures give the same clusters. -/
def run {L : ℕ} (s : Finset (Site L)) (x y : ↥s) : Prop :=
  (x.val.1 = y.val.1 ∧ ∀ j ∈ uIcc x.val.2 y.val.2, (x.val.1,j) ∈ s) ∨
  (x.val.2 = y.val.2 ∧ ∀ i ∈ uIcc x.val.1 y.val.1, (i,x.val.2) ∈ s)

noncomputable def clusters {L : ℕ} (s : Finset (Site L)) : ℕ := Nat.card (Quot (run s))

/-- The expected black cluster count minus the expected white count. -/
noncomputable def meanEuler (L : ℕ) (p : ℝ) : ℝ :=
  ∑ s : Finset (Site L), ((clusters s : ℝ) - clusters sᶜ) *
    p ^ s.card * (1-p) ^ sᶜ.card

/-- An explicit polynomial with integer coefficients, viewed over the reals. -/
noncomputable def eulerPoly (L : ℕ) : ℝ[X] :=
  ∑ s : Finset (Site L), C ((clusters s : ℝ) - clusters sᶜ) *
    X ^ s.card * (1-X) ^ sᶜ.card

noncomputable def curvature (L : ℕ) : ℝ[X] :=
  derivative (derivative (eulerPoly L))

def inflects (L : ℕ) (p : ℝ) : Prop :=
  p ∈ Ioo (0:ℝ) 1 ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    deriv (deriv (meanEuler L)) (p-h) * deriv (deriv (meanEuler L)) (p+h) < 0

theorem main : ∀ L : ℕ,
    (∀ p : ℝ, meanEuler L p = (eulerPoly L).eval p) ∧
    (∀ p : ℝ, meanEuler L (1-p) = -meanEuler L p) ∧
    (∀ p : ℝ, inflects L p ↔ p ∈ Ioo (0:ℝ) 1 ∧
      Odd (rootMultiplicity p (curvature L))) ∧
    (∀ p : ℝ, inflects L (1-p) ↔ inflects L p) ∧
    (2 ≤ L → curvature L ≠ 0 ∧ inflects L (1/2)) := by
  sorry

end OMA.S_mo_294752
