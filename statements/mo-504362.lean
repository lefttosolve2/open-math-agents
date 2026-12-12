import Mathlib.Analysis.Convolution

/-!
# Quantitative convolution bounds for mean-zero Lipschitz functions

Source https://mathoverflow.net/questions/504362
Question by Robert A. Vandermeulen. Formalization and proof by @kimihiro64.

Use zero extensions, with Lipschitz control only on the closed unit interval.
In particular neither endpoint value is required to vanish. The lower bound
is given by finite arithmetic on the ceilings of the two Lipschitz bounds.

For fixed f the infimum tends to zero. The second clause gives a quantitative
upper estimate by taking r = 2 / sqrt K for K at least 64. The last clause
expresses the zero limit using admissible witnesses for every sufficiently
large K. The norm is nonnegative, so no attainment assumption is needed.
-/

open MeasureTheory Set
open scoped NNReal
noncomputable section
namespace OMA.S_mo_504362

def Admissible (L : ℝ≥0) (f : ℝ → ℝ) : Prop :=
  Integrable f ∧ Function.support f ⊆ Icc (0 : ℝ) 1 ∧
    LipschitzOnWith L f (Icc (0 : ℝ) 1) ∧
    (∫ x, |f x|) = 1 ∧ (∫ x, f x) = 0

def mass (f g : ℝ → ℝ) : ℝ :=
  ∫ t, |convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume t|

def scale (L : ℝ≥0) : ℕ := 32 * (⌈(L : ℝ)⌉₊ + 1) ^ 2

def update (N : ℕ) (u : ℝ) : ℝ := u ^ 2 / (4 * 2 ^ N)

def iterateBound (N : ℕ) : ℕ → ℝ → ℝ
  | 0, u => u
  | t + 1, u => iterateBound N t (update N u)

def budget (L : ℝ≥0) : ℕ := 2 * scale L ^ 2

def detect (L : ℝ≥0) : ℝ :=
  (1 / (32 * (scale L : ℝ))) / 4 ^ (scale L ^ 2)

def lower (L K : ℝ≥0) : ℝ :=
  iterateBound (budget L + budget K) (budget L + budget K + 1) (min (detect L) (detect K))

theorem main :
    ∀ (L : ℝ≥0) (f : ℝ → ℝ), Admissible L f →
      (∀ (K : ℝ≥0) (g : ℝ → ℝ), Admissible K g →
        0 < lower L K ∧ lower L K ≤ mass f g) ∧
      (∀ (K : ℝ≥0) (r : ℝ), 0 < r → 4*r ≤ 1 → 4 ≤ (K : ℝ)*r^2 →
        ∃ g, Admissible K g ∧ mass f g ≤ 12*(L : ℝ)*r) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K₀ : ℝ≥0, ∀ K ≥ K₀,
        ∃ g, Admissible K g ∧ mass f g < ε) := by sorry

end OMA.S_mo_504362
end
