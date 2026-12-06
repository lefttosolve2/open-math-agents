import Mathlib

/-!
# Metric entropy of an ellipsoid in real ℓ²

MathOverflow user197284 asks how the number of balls needed to cover an
ellipsoid depends on the product of its axes. Here s(j) is the semiaxis
with index j + 1, the reciprocal of the weight a(j + 1) in the question.
Centers may be anywhere in the ambient Hilbert space and balls are closed.

The theorem identifies the weighted-series definition, proves compactness
for axes tending to zero, and bounds the minimum covering cardinality on
both sides using products of semiaxes. If the axes are bounded above and
below by positive multiples of (j + 1)^(-p), the logarithm of the covering
number has order r^(-1/p) for all sufficiently small positive radii r.

Question and references
https://mathoverflow.net/questions/499577/
Thomas Allard and Helmut Bölcskei, Metric Entropy of Ellipsoids in Banach
Spaces, https://arxiv.org/abs/2504.18321.
-/

open scoped BigOperators Classical ENNReal
open Set Metric MeasureTheory MeasureTheory.Measure
noncomputable section
namespace OMA.S_mo_499577

abbrev Hilb := lp (fun _ : ℕ => ℝ) 2

def ellipsoid (s : ℕ → ℝ) : Set Hilb :=
  {x | ∀ F : Finset ℕ, ∑ i ∈ F, (x i / s i)^2 ≤ 1}

def covers {X : Type*} [PseudoMetricSpace X] (r : ℝ) (A : Set X) (C : Finset X) :=
  ∀ x ∈ A, ∃ c ∈ C, dist x c ≤ r

def coverNumber (s : ℕ → ℝ) (r : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset Hilb, covers r (ellipsoid s) C ∧ C.card = k}

theorem main :
    (∀ (s : ℕ → ℝ) (x : Hilb), x ∈ ellipsoid s ↔
      Summable (fun j => (x j/s j)^2) ∧ (∑' j, (x j/s j)^2) ≤ 1) ∧
    (∀ s : ℕ → ℝ, (∀ i, 0 < s i) →
      (∀ q : ℝ, 0 < q → ∃ n : ℕ, ∀ i, n ≤ i → s i ≤ q) → IsCompact (ellipsoid s)) ∧
    (∀ s : ℕ → ℝ, (∀ i, 0 < s i) → ∀ r : ℝ, 0 < r → ∀ n : ℕ,
      (∀ j, n ≤ j → s j ≤ r/2) →
      (∃ D : Finset Hilb, covers r (ellipsoid s) D ∧ D.card = coverNumber s r) ∧
      (∀ m : ℕ, (∏ i : Fin m, s i.val) ≤ (coverNumber s r : ℝ)*r^m) ∧
      (coverNumber s r : ℝ) ≤ ∏ i : Fin n, 2*max (s i.val) (r/4)/(r/4)) ∧
    (∀ (s : ℕ → ℝ) (p A B : ℝ), 0 < p → 0 < A → 0 < B →
      (∀ j : ℕ, A/((j:ℝ)+1)^p ≤ s j) → (∀ j : ℕ, s j ≤ B/((j:ℝ)+1)^p) →
      ∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
        (∃ D : Finset Hilb, covers r (ellipsoid s) D ∧ D.card = coverNumber s r) ∧
        c/r^(p⁻¹) ≤ Real.log (coverNumber s r) ∧ Real.log (coverNumber s r) ≤ C/r^(p⁻¹)) := by
  sorry

end OMA.S_mo_499577
