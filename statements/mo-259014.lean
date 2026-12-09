import Mathlib

/-!
# Gagliardo-Nirenberg inequality with a BMO term

Source: https://mathoverflow.net/questions/259014
Credit: @SirMacke

The question asks whether the inequality
  ‖∇u‖_{L^{2p}(ℝ^N)} ≤ c |u|_{BMO(ℝ^N)} ‖∇²u‖_{L^p(ℝ^N)}
holds for every `u ∈ BMO(ℝ^N)` with `∇²u ∈ L^p(ℝ^N; ℝ^{N×M})`, where `N ≥ 2` and `1 < p < ∞`
(proved by Strzelecki, Bull. LMS 38 (2006), for `u ∈ W^{2,p}(ℝ^N)`).

Conventions of this formalization:
* `u : ℝ^N → ℝ^M` (the source writes the Hessian as `ℝ^{N×M}`-valued; we allow vector-valued
  `u`, which contains the scalar case `M = 1`); the constant `c` may depend on `N`, `M`, `p`.
* `u ∈ BMO` means `u` is locally integrable and its BMO seminorm
  `sup_B ⨍_B |u - u_B|` (sup over all open balls `B`) is finite. Using balls instead of cubes
  changes the seminorm only up to a dimensional constant, which is absorbed into `c`.
* Derivatives are weak (distributional) derivatives: `G i` is the weak partial derivative
  `∂_i u` and `H i j` is `∂_j (∂_i u)`, all locally integrable; the hypothesis is
  `H i j ∈ L^p` for all `i j`. (For `u ∈ L¹_loc` with `∇²u ∈ L^p`, the first weak derivatives
  automatically exist in `W^{1,p}_loc`, so assuming that they exist is no restriction.)
* Pointwise norms of `∇u` and `∇²u` are Euclidean (Frobenius) norms. Norms are in `ℝ≥0∞`,
  so the conclusion also asserts `∇u ∈ L^{2p}`.
-/

namespace OMA.S_mo_259014

open MeasureTheory

/-- `ℝ^N`. -/
abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- The BMO seminorm `sup_B ⨍_B |u - u_B|`, the supremum over all open balls `B ⊆ ℝ^N`. -/
noncomputable def bmoSeminorm {N M : ℕ} (u : E N → E M) : ENNReal :=
  ⨆ (x : E N) (r : ℝ) (_ : 0 < r),
    ⨍⁻ y, ‖u y - ⨍ z in Metric.ball x r, u z‖ₑ ∂(volume.restrict (Metric.ball x r))

/-- `g` is the weak partial derivative of `f` in the `i`-th coordinate direction:
`∫ (∂_i φ) f = - ∫ φ g` for every smooth compactly supported test function `φ`. -/
def HasWeakPartial {N M : ℕ} (f : E N → E M) (i : Fin N) (g : E N → E M) : Prop :=
  LocallyIntegrable f ∧ LocallyIntegrable g ∧
    ∀ φ : E N → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, (fderiv ℝ φ x (EuclideanSpace.single i 1)) • f x = - ∫ x, φ x • g x

theorem main : ∀ N M : ℕ, 2 ≤ N → 1 ≤ M → ∀ p : ℝ, 1 < p →
    ∃ c : ℝ, 0 < c ∧
      ∀ (u : E N → E M) (G : Fin N → E N → E M) (H : Fin N → Fin N → E N → E M),
        LocallyIntegrable u → bmoSeminorm u < ⊤ →
        (∀ i, HasWeakPartial u i (G i)) →
        (∀ i j, HasWeakPartial (G i) j (H i j)) →
        (∀ i j, MemLp (H i j) (ENNReal.ofReal p)) →
        eLpNorm (fun x => Real.sqrt (∑ i, ‖G i x‖ ^ 2)) (ENNReal.ofReal (2 * p)) ≤
          ENNReal.ofReal c * bmoSeminorm u *
            eLpNorm (fun x => Real.sqrt (∑ i, ∑ j, ‖H i j x‖ ^ 2)) (ENNReal.ofReal p) := by
  sorry

end OMA.S_mo_259014
