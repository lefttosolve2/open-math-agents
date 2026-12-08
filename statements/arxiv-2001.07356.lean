import Mathlib

/-!
# Stability of the saddle solutions for the Allen-Cahn equation

Source: https://arxiv.org/abs/2001.07356 (Liu, Wang, Wei).
Open conjecture quoted there: "saddle solutions in dimensions `2m ≥ 8` should be global minimizers of
the energy functional" `E(u) = ∫ (1/2)|∇u|² + (1-u²)²/4`.

Setting: `ℝ^{2m} = ℝ^m × ℝ^m`, realised as `EuclideanSpace ℝ (Fin m ⊕ Fin m)`, points `(x, y)`.
The saddle solution (Cabré–Terra) is the solution of `-Δu = u - u³` with `|u| ≤ 1`, depending only
on `(|x|, |y|)`, odd under the swap `(x,y) ↦ (y,x)`, and positive where `|x| > |y|`
(so it vanishes exactly on the Simons cone `|x| = |y|`). It is unique; we quantify over all such `u`.
"Global minimizer" = minimizer w.r.t. every smooth compactly supported perturbation
(the energy difference integrand is compactly supported, so the integral is finite).
-/

namespace OMA.S_arxiv_2001_07356

open MeasureTheory InnerProductSpace Laplacian

/-- `|x|²` of the first block of coordinates. -/
noncomputable def xNormSq {m : ℕ} (p : EuclideanSpace ℝ (Fin m ⊕ Fin m)) : ℝ :=
  ∑ i : Fin m, (p (Sum.inl i)) ^ 2

/-- `|y|²` of the second block of coordinates. -/
noncomputable def yNormSq {m : ℕ} (p : EuclideanSpace ℝ (Fin m ⊕ Fin m)) : ℝ :=
  ∑ i : Fin m, (p (Sum.inr i)) ^ 2

/-- The swap `(x, y) ↦ (y, x)`. -/
noncomputable def swap {m : ℕ} (p : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    EuclideanSpace ℝ (Fin m ⊕ Fin m) :=
  WithLp.toLp 2 (fun j => p (Sum.swap j))

/-- Energy density `(1/2)|∇u|² + (1-u²)²/4`. -/
noncomputable def density {m : ℕ} (u : EuclideanSpace ℝ (Fin m ⊕ Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin m ⊕ Fin m)) : ℝ :=
  (1 / 2) * ‖fderiv ℝ u p‖ ^ 2 + (1 - (u p) ^ 2) ^ 2 / 4

/-- `u` is the Cabré–Terra saddle solution of `-Δu = u - u³` in `ℝ^{2m}`. -/
def IsSaddle {m : ℕ} (u : EuclideanSpace ℝ (Fin m ⊕ Fin m) → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧
  (∀ p, -(Δ u) p = u p - (u p) ^ 3) ∧
  (∀ p, |u p| ≤ 1) ∧
  (∀ p q, xNormSq p = xNormSq q → yNormSq p = yNormSq q → u p = u q) ∧
  (∀ p, u (swap p) = - u p) ∧
  (∀ p, yNormSq p < xNormSq p → 0 < u p)

/-- Conjecture: for `m ≥ 4` (dimension `2m ≥ 8`) the saddle solution is a global minimizer of the
energy: no smooth compactly supported perturbation decreases it. -/
theorem main : ∀ (m : ℕ), 4 ≤ m → ∀ (u : EuclideanSpace ℝ (Fin m ⊕ Fin m) → ℝ), IsSaddle u →
    ∀ (φ : EuclideanSpace ℝ (Fin m ⊕ Fin m) → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
    0 ≤ ∫ p, (density (fun q => u q + φ q) p - density u p) := by
  sorry

end OMA.S_arxiv_2001_07356
