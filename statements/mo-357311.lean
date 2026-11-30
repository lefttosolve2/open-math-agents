import Mathlib

/-!
# Ancient heat equation and Liouville's theorem

https://mathoverflow.net/questions/357311

The forward heat gradient estimate supplied in the question implies that every
bounded classical ancient heat solution on Euclidean space is constant.
The operator norm of the spatial derivative is the Euclidean gradient norm.
-/

namespace OMA.S_mo_357311

open Set
open scoped Laplacian

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def HeatOn {n : ℕ} (u : ℝ → Space n → ℝ) (closed interior : Set ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (closed ×ˢ univ) ∧
  (∀ t ∈ closed, ContDiff ℝ 2 (u t)) ∧
  ∀ t ∈ interior, ∀ x, HasDerivAt (fun s => u s x) (Δ (u t) x) t

def ForwardGradientEstimate (n : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : ℝ → Space n → ℝ) (T : ℝ), 0 < T →
    HeatOn v (Icc 0 T) (Ioo 0 T) →
    (∃ B : ℝ, ∀ s ∈ Icc 0 T, ∀ x, ‖v s x‖ ≤ B) →
    ∀ M : ℝ, (∀ x, ‖v 0 x‖ ≤ M) →
      ∀ x, ‖fderiv ℝ (v T) x‖ ≤ C * M / Real.sqrt T

theorem main :
    ∀ n : ℕ, ForwardGradientEstimate n → ∀ u : ℝ → Space n → ℝ,
      HeatOn u (Iic 0) (Iio 0) →
      (∃ M : ℝ, ∀ t ≤ 0, ∀ x, ‖u t x‖ ≤ M) →
      ∃ c : ℝ, ∀ t ≤ 0, ∀ x, u t x = c := by
  sorry

end OMA.S_mo_357311
