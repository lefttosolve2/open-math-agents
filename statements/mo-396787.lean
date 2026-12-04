import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# A more general version of the Fejer-Riesz theorem

Source: https://mathoverflow.net/questions/396787
Credit: @gawydion

The classical Fejer-Riesz theorem says that a complex Laurent polynomial that is nonnegative on
the unit circle `𝕋 = {z ∈ ℂ | |z| = 1}` equals `|q(z)|²` for some Laurent polynomial `q`.
The question asks whether the same holds with coefficients in `C(X, ℂ)` for an arbitrary compact
topological space `X`: if `p(x, z) = ∑_{|k| ≤ N} c_k(x) z^k` is real and nonnegative on `X × 𝕋`,
does there exist `q(x, z) = ∑_{|k| ≤ M} d_k(x) z^k` with `d_k ∈ C(X, ℂ)` such that
`p(x, z) = |q(x, z)|²` for all `(x, z) ∈ X × 𝕋`?
-/

namespace OMA.S_mo_396787

/-- Evaluation of a continuous-coefficient Laurent polynomial of degree at most `N` on `X × 𝕋`. -/
noncomputable def evalLaurent {X : Type} [TopologicalSpace X] (N : ℕ)
    (c : ℤ → C(X, ℂ)) (x : X) (z : Circle) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k x * (z : ℂ) ^ k

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X]
      (N : ℕ) (c : ℤ → C(X, ℂ)),
      (∀ (x : X) (z : Circle),
        (evalLaurent N c x z).im = 0 ∧ 0 ≤ (evalLaurent N c x z).re) →
      ∃ (M : ℕ) (d : ℤ → C(X, ℂ)),
        ∀ (x : X) (z : Circle),
          evalLaurent N c x z = (Complex.normSq (evalLaurent M d x z) : ℂ) := by
  sorry

end OMA.S_mo_396787
