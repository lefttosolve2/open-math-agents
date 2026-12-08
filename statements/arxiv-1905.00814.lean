import Mathlib

/-!
# Of commutators and Jacobians

Source: https://arxiv.org/abs/1905.00814
Credit: @SirMacke

Iwaniec's conjecture (Conjecture 1.1 of the paper, from T. Iwaniec, "Nonlinear commutators and
Jacobians", J. Fourier Anal. Appl. 3 (1997)): for `p ∈ (1, ∞)` there exists a continuous map
`E : L^p(ℝ^d) → Ẇ^{1,pd}(ℝ^d)^d` with `J ∘ E = id`, where `J u = det ∇u = det (∂_i u_j)` and
`Ẇ^{1,q} = {v ∈ L¹_loc : ∂_i v ∈ L^q for all i}` with seminorm `‖∇v‖_q`.

Formalization: `E f = (u_j)` is a family of locally integrable functions, `G f j i` is the weak
derivative `∂_i u_j` (tested against smooth compactly supported functions), lying in `L^{pd}`.
`J u = f` a.e. Continuity of `E` is continuity into `Ẇ^{1,pd}(ℝ^d)^d`, i.e. of the map
`f ↦ ∇(E f)` into `L^{pd}` (the norm of the homogeneous space is `‖∇u‖_{pd}`, so constants are
irrelevant); this is checked componentwise (all `d²` partial derivatives).
The paper works in dimension `d ≥ 2`.
-/

open MeasureTheory

namespace OMA.S_arxiv_1905_00814

/-- `g` is the weak partial derivative `∂_i v` on `ℝ^d`: `∫ v ∂_i φ = - ∫ g φ` for every smooth
compactly supported test function `φ`. -/
def IsWeakPartial {d : ℕ} (v g : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ∫ x, v x * fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) = - ∫ x, g x * φ x

theorem main : ∀ (d : ℕ), 2 ≤ d → ∀ (p : ENNReal), 1 < p → p < ⊤ →
    ∃ (E : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →
            Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
      (G : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →
            Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ f j, LocallyIntegrable (E f j) volume) ∧
      (∀ f j i, MemLp (G f j i) (p * (d : ENNReal)) volume) ∧
      (∀ f j i, IsWeakPartial (E f j) (G f j i) i) ∧
      (∀ f, (fun x => Matrix.det (Matrix.of fun i j => G f j i x)) =ᵐ[volume] ⇑f) ∧
      (∀ f : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin d))), ∀ ε : ENNReal, 0 < ε →
        ∃ δ : ENNReal, 0 < δ ∧ ∀ g : Lp ℝ p (volume : Measure (EuclideanSpace ℝ (Fin d))),
          eLpNorm (⇑(f - g)) p volume < δ →
          ∀ j i, eLpNorm (G f j i - G g j i) (p * (d : ENNReal)) volume < ε) := by
  sorry

end OMA.S_arxiv_1905_00814
