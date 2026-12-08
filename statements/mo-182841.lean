import Mathlib

/-!
# Capacity approximations by sets with regular boundary

Source: https://mathoverflow.net/questions/182841
Credit: @SirMacke

Let `f : ℝ² → ℝ₊` be continuous and compactly supported, `a > 0`, and `S := f⁻¹([a, ∞))`
(a compact set). Let `C(E)` be the logarithmic capacity of a capacitable set `E ⊆ ℝ²`.
The source asks which conditions on `f` ensure that there is a sequence of capacitable sets
`Sₙ ⊆ S` with regular (say Lipschitz) border such that `C(Sₙ) → C(S)`, and "in particular, is
continuity a sufficient condition?". This file states that definite question: continuity
(with compact support, `f ≥ 0`) is sufficient, for every `a > 0`.

Definitions (Mathlib has no logarithmic capacity or Lipschitz domains):
* Logarithmic energy of a measure `μ`: `I(μ) = ∬ log (1/|x - y|) dμ(x) dμ(y) ∈ (-∞, +∞]`,
  computed as (positive part) - (negative part), the kernel being `+∞` on the diagonal.
* For compact `K`: `V(K) = inf {I(μ) | μ Borel probability measure, μ(ℝ² \ K) = 0}` and
  `cap K = exp (-V(K))` (so `cap K = 0` when `V(K) = +∞`).
* For any set `E`: inner capacity `sup {cap K | K ⊆ E compact}`, outer capacity
  `inf {inner capacity of U | U ⊇ E open}`; `E` is capacitable when they agree, and then
  `C(E)` is this common value (we use the inner capacity as `C`).
* `E` has Lipschitz border: near every point `p` of its frontier, after a rotation (a linear
  isometry of ℝ²), `E` is locally the region strictly below the graph of a Lipschitz function
  `g : ℝ → ℝ` (interior of `E` = `{y < g x}`, frontier of `E` = `{y = g x}`, inside a ball).
-/

namespace OMA.S_mo_182841

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- The plane `ℝ²` with its Euclidean distance. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Positive part of the logarithmic kernel `log (1 / |x - y|)`, equal to `+∞` on the diagonal. -/
noncomputable def kernelPos (x y : Plane) : ℝ≥0∞ :=
  if x = y then ∞ else ENNReal.ofReal (-Real.log (dist x y))

/-- Negative part of the logarithmic kernel `log (1 / |x - y|)`. -/
noncomputable def kernelNeg (x y : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log (dist x y))

/-- Logarithmic energy `∬ log (1/|x-y|) dμ dμ`, with values in `EReal`. -/
noncomputable def logEnergy (μ : Measure Plane) : EReal :=
  ((∫⁻ x, ∫⁻ y, kernelPos x y ∂μ ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ x, ∫⁻ y, kernelNeg x y ∂μ ∂μ : ℝ≥0∞) : EReal)

/-- Robin constant `V(K)`: infimum of the energy over probability measures carried by `K`. -/
noncomputable def robinConst (K : Set Plane) : EReal :=
  ⨅ (μ : Measure Plane) (_ : μ univ = 1) (_ : μ Kᶜ = 0), logEnergy μ

/-- Logarithmic capacity of a compact set: `exp (-V(K))`. -/
noncomputable def capCompact (K : Set Plane) : ℝ≥0∞ :=
  EReal.exp (-robinConst K)

/-- Inner logarithmic capacity. This is `C(E)` for a capacitable set `E`. -/
noncomputable def innerCap (E : Set Plane) : ℝ≥0∞ :=
  ⨆ (K : Set Plane) (_ : IsCompact K) (_ : K ⊆ E), capCompact K

/-- Outer logarithmic capacity. -/
noncomputable def outerCap (E : Set Plane) : ℝ≥0∞ :=
  ⨅ (U : Set Plane) (_ : IsOpen U) (_ : E ⊆ U), innerCap U

/-- A set is capacitable when its inner and outer capacities agree. -/
def Capacitable (E : Set Plane) : Prop :=
  innerCap E = outerCap E

/-- `E` has Lipschitz border: near each frontier point, after a rotation, `E` is the region
below the graph of a Lipschitz function. -/
def LipschitzBorder (E : Set Plane) : Prop :=
  ∀ p ∈ frontier E, ∃ (R : Plane ≃ₗᵢ[ℝ] Plane) (r : ℝ) (g : ℝ → ℝ) (L : NNReal),
    0 < r ∧ LipschitzWith L g ∧
    Metric.ball p r ∩ interior E = Metric.ball p r ∩ {q | R q 1 < g (R q 0)} ∧
    Metric.ball p r ∩ frontier E = Metric.ball p r ∩ {q | R q 1 = g (R q 0)}

theorem main :
    ∀ f : Plane → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∀ a : ℝ, 0 < a →
        ∃ S : ℕ → Set Plane,
          (∀ n, S n ⊆ f ⁻¹' Ici a) ∧ (∀ n, LipschitzBorder (S n)) ∧
          (∀ n, Capacitable (S n)) ∧
          Tendsto (fun n => innerCap (S n)) atTop (𝓝 (innerCap (f ⁻¹' Ici a))) := by
  sorry

end OMA.S_mo_182841
