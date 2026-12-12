import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H2_R1
import Mathlib

/-!
# Metrizability & Wang–Xu Even/Odd Dimension Split (`smooth_known_cases.R1.H2.R1.H4.R1`)

We deepen `OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H2_R1.H4`
(topological sphere recognition in the three exceptional Kervaire–Milnor / Wang–Xu dimensions
`{12, 56, 61}` where `Θ_n = 0`):

1. **Automatic Metrizability, Nonemptiness, & Parity Classification (`H1`)**: every compact
   Hausdorff second-countable smooth manifold `M` homotopy equivalent to `S^n` (`n ∈ {12, 56, 61}`)
   is automatically metrizable (by Urysohn's metrization theorem) and nonempty (pulling back a
   point of `S^n` along the homotopy equivalence), and `n ∈ {12, 56}` (even dimensions `4 ∣ n`)
   or `n = 61` (the unique odd dimension `> 5` with `Θ_n = 0`, Wang–Xu 2017).
2. **Even Wang–Xu Dimensions `{12, 56}` (`H2`)**: topological sphere recognition in dimensions
   `12` and `56` for metrizable nonempty smooth manifolds.
3. **Odd Wang–Xu Dimension `61` (`H3`)**: topological sphere recognition in dimension `61` for
   metrizable nonempty smooth manifolds.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H2_R1_H4_R1

open Metric PoincareConjecture Set TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

/-- Automatic metrizability, nonemptiness (from `M ≃ₕ S^n`), and parity split for
`n ∈ {12, 56, 61}`. -/
def H1 : Prop :=
  ∀ (n : ℕ), n ∈ ({12, 56, 61} : Set ℕ) →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      [PathConnectedSpace M] [CompactSpace M] [SecondCountableTopology M],
      M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      MetrizableSpace M ∧ Nonempty M ∧ (n ∈ ({12, 56} : Set ℕ) ∨ n = 61)

/-- Even Kervaire–Milnor / Isaksen–Wang–Xu dimensions `{12, 56}`. -/
def H2 : Prop :=
  ∀ (n : ℕ), n ∈ ({12, 56} : Set ℕ) →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      [PathConnectedSpace M] [CompactSpace M] [SecondCountableTopology M]
      [MetrizableSpace M] [Nonempty M],
      let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
      M ≃ₕ S → Nonempty (M ≃ₜ S)

/-- Unique odd Wang–Xu dimension `61` (`Θ_61 = 0`). -/
def H3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 61)) M] [IsManifold (𝓡 61) ∞ M]
    [PathConnectedSpace M] [CompactSpace M] [SecondCountableTopology M]
    [MetrizableSpace M] [Nonempty M],
    let S := sphere (0 : EuclideanSpace ℝ (Fin 62)) 1
    M ≃ₕ S → Nonempty (M ≃ₜ S)

theorem main : H1 → H2 → H3 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H2_R1.H4 := by
  intro h1 h2 h3 n hn M _ _ _ _ _ _ _
  dsimp only
  intro hhe
  obtain ⟨hmet, hne, hsplit⟩ := h1 n hn M hhe
  rcases hsplit with heven | rfl
  · exact @h2 n heven M _ _ _ _ _ _ _ hmet hne hhe
  · exact @h3 M _ _ _ _ _ _ _ hmet hne hhe

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R1_H2_R1_H4_R1
