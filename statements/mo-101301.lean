import Mathlib

/-!
# Continuous positive-definite function with prescribed support

Source: https://mathoverflow.net/questions/101301
-- Credit: @max-otc

For a locally compact Abelian (Hausdorff) group `G` with Haar measure `μ` and a
compact neighborhood `C` of the identity, there exists a continuous,
non-negative real-valued, positive-definite, absolutely integrable function
`φ : G → ℂ` with `φ 0 ≠ 0` whose support (closure of the non-zero set) is
contained in `C`.
-/

namespace OMA.S_mo_101301

theorem main :
    ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
      [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (μ : MeasureTheory.Measure G) [μ.IsAddHaarMeasure] (C : Set G),
      IsCompact C →
      C ∈ nhds (0 : G) →
      ∃ φ : G → ℂ,
        Continuous φ ∧
        (∀ x, 0 ≤ (φ x).re ∧ (φ x).im = 0) ∧
        φ 0 ≠ 0 ∧
        (∀ (n : ℕ) (x : Fin n → G) (c : Fin n → ℂ),
          0 ≤ (∑ i, ∑ j, c i * star (c j) * φ (x i - x j)).re ∧
          (∑ i, ∑ j, c i * star (c j) * φ (x i - x j)).im = 0) ∧
        MeasureTheory.Integrable φ μ ∧
        closure (Function.support φ) ⊆ C := by
  sorry

end OMA.S_mo_101301
