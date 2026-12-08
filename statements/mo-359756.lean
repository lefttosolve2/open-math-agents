import Mathlib

/-!
# The bidual of the space of divergence-free vector fields

Source: https://mathoverflow.net/questions/359756
Credit: @bufoproover

For each natural number n > 1, consider the real Banach space
L¹(ℝⁿ, ℝⁿ) and its subspace N of vector fields with zero distributional
divergence. Here ℝⁿ has its Euclidean norm and coordinates indexed by
Fin n, from 0 through n - 1. The L¹ space uses Lebesgue measure on all of
ℝⁿ and identifies fields that agree almost everywhere.

A field u belongs to N if the integral of the Euclidean pairing of u
with the gradient of φ is zero for every smooth, compactly supported,
real-valued test function φ on ℝⁿ. The pairing is written as the Fréchet
derivative of φ at x applied to u(x). The minus sign in the definition
of distributional divergence does not affect this vanishing condition.

The source asks for a workable description of the bidual and then asks
whether N is complemented in it. It notes that the annihilator of N
is called the space of closed currents, that neither N in the ambient L¹
space nor its annihilator in the ambient L∞ space is complemented, and
that N is not an L-summand in its bidual.

The complementability question is stated affirmatively: for every n > 1,
there is a bounded real-linear projection onto the canonical copy of N
in its bidual. The bidual uses continuous real-linear duals with the
operator norm, and N has the inherited L¹ norm. The projection is expressed
as a continuous linear map from the bidual to N that is a left inverse to
the canonical evaluation embedding. No bound on its norm is prescribed.
-/

namespace OMA.S_mo_359756

open MeasureTheory

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def testPairing {n : ℕ}
    (φ : TestFunction (⊤ : TopologicalSpace.Opens (E n)) ℝ ⊤) :
    StrongDual ℝ (Lp (E n) 1 (volume : Measure (E n))) := by
  have hmem : MemLp (fderiv ℝ (φ : E n → ℝ)) ⊤ (volume : Measure (E n)) :=
    (φ.contDiff.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv ℝ)
  letI : ENNReal.HolderConjugate ⊤ 1 := inferInstance
  exact (ContinuousLinearMap.id ℝ (StrongDual ℝ (E n))).lpPairing
    (volume : Measure (E n)) ⊤ 1 (hmem.toLp (fderiv ℝ (φ : E n → ℝ)))

noncomputable def N (n : ℕ) : Submodule ℝ (Lp (E n) 1 (volume : Measure (E n))) :=
  ⨅ φ : TestFunction (⊤ : TopologicalSpace.Opens (E n)) ℝ ⊤,
    (testPairing φ).ker

theorem main :
    ∀ n : ℕ, 1 < n →
      ∃ P : StrongDual ℝ (StrongDual ℝ (N n)) →L[ℝ] (N n),
        Function.LeftInverse P (NormedSpace.inclusionInDoubleDual ℝ (N n)) := by
  sorry

end OMA.S_mo_359756
