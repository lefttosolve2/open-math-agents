import Mathlib

/-!
# Poincaré type inequality comparing a vector field and its Lie derivative

Source: https://mathoverflow.net/questions/282821
Credit: @SirMacke

Source text: a function `f ∈ W^{1,2}_loc` is in the space `W^{1,2}_{-τ}` if
`∫_{ℝⁿ} f² |x|^{2τ-n} < ∞` and `∫_{ℝⁿ} |∂_k f|² |x|^{2τ+2-n} < ∞` for all `k = 1, …, n`.
Given a vector field `Z` in `W^{1,2}_{-τ}`, `τ > 0`, on `(ℝⁿ, g = g_Euc)`, does
`∫_{ℝⁿ} |Z|² |x|^{2τ-n} ≤ C ∫_{ℝⁿ} |L_Z g|² |x|^{2τ+2-n}` hold?
(The source attributes it to Corvino–Schoen, J. Differential Geom. 73 (2006), pp. 196–198.)

Formalization choices:
* `∂_k f` is the weak partial derivative: a locally integrable `D` with
  `∫ f ∂_k φ = -∫ D φ` for every smooth compactly supported test function `φ`.
  `W^{1,2}_loc` means `f` and its weak first partials are in `L²` on every compact set.
* A vector field `Z` is in `W^{1,2}_{-τ}` when each component `Z i` is. `D i k` stands for
  the weak derivative `∂_k Z_i`; weak derivatives are unique a.e., so the inequality does not
  depend on which representatives are chosen.
* For the Euclidean metric, `(L_Z g)_{ij} = ∂_i Z_j + ∂_j Z_i`, so
  `|L_Z g|² = ∑_{i,j} (∂_i Z_j + ∂_j Z_i)²` and `|Z|² = ∑_i Z_i²`.
* "Holds" is read as: for every dimension `n ≥ 1` and every `τ > 0` there is a constant `C`
  (depending only on `n` and `τ`) such that the inequality holds for every such `Z`.
  `|x|^a` is `‖x‖ ^ a` (real power); the point `x = 0` is a null set.
-/

namespace OMA.S_mo_282821

open MeasureTheory

/-- `D` is the weak partial derivative `∂_k f` on `ℝⁿ`. -/
def HasWeakPartial {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (k : Fin n)
    (D : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  LocallyIntegrable f ∧ LocallyIntegrable D ∧
    ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, f x * fderiv ℝ φ x (EuclideanSpace.single k 1) = -∫ x, D x * φ x

/-- `f` is in `L²` on every compact subset of `ℝⁿ`. -/
def MemL2Loc {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → MemLp f 2 (volume.restrict K)

/-- `f ∈ W^{1,2}_{-τ}`, with `D k` the weak partial derivative `∂_k f`. -/
def MemWeighted {n : ℕ} (τ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (D : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  -- `f ∈ W^{1,2}_loc`, with weak partial derivatives `D k`
  MemL2Loc f ∧ (∀ k, HasWeakPartial f k (D k) ∧ MemL2Loc (D k)) ∧
  -- `∫ f² |x|^{2τ-n} < ∞`
  Integrable (fun x => f x ^ 2 * ‖x‖ ^ (2 * τ - n)) ∧
  -- `∫ |∂_k f|² |x|^{2τ+2-n} < ∞` for every `k`
  ∀ k, Integrable (fun x => D k x ^ 2 * ‖x‖ ^ (2 * τ + 2 - n))

/-- MathOverflow 282821: the weighted inequality `∫ |Z|² |x|^{2τ-n} ≤ C ∫ |L_Z g|² |x|^{2τ+2-n}`
for vector fields `Z ∈ W^{1,2}_{-τ}` on Euclidean `ℝⁿ`, `τ > 0`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ τ : ℝ, 0 < τ → ∃ C : ℝ,
      ∀ (Z : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
        (D : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ i, MemWeighted τ (Z i) (D i)) →
        ∫ x, (∑ i, Z i x ^ 2) * ‖x‖ ^ (2 * τ - n) ≤
          C * ∫ x, (∑ i, ∑ j, (D j i x + D i j x) ^ 2) * ‖x‖ ^ (2 * τ + 2 - n) := by
  sorry

end OMA.S_mo_282821
