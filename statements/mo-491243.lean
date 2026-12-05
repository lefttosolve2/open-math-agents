import Mathlib

/-!
# A positive weight for a Laplacian with drift

Source: https://mathoverflow.net/questions/491243

In Euclidean space, a positive smooth density puts the drift
operator into weighted divergence form exactly when the drift
is a gradient. The sign of the exponent follows from the choice
of the Laplacian as the sum of the pure second derivatives.
The second statement gives the first variation of the weighted
energy on compactly supported test functions.
-/

namespace OMA.S_mo_491243

open MeasureTheory

abbrev Space (n : ℕ) := Fin n → ℝ

noncomputable def partialDeriv {n : ℕ} (u : Space n → ℝ) (i : Fin n) (x : Space n) : ℝ :=
  fderiv ℝ u x (Pi.single i 1)

noncomputable def laplacian {n : ℕ} (u : Space n → ℝ) (x : Space n) : ℝ :=
  ∑ i : Fin n, partialDeriv (partialDeriv u i) i x

noncomputable def withDrift {n : ℕ} (b : Space n → Space n)
    (u : Space n → ℝ) (x : Space n) : ℝ :=
  laplacian u x + ∑ i : Fin n, b x i * partialDeriv u i x

noncomputable def weighted {n : ℕ} (w u : Space n → ℝ) (x : Space n) : ℝ :=
  (∑ i : Fin n, partialDeriv (fun y => w y * partialDeriv u i y) i x) / w x

noncomputable def energy {n : ℕ} (w f u : Space n → ℝ) : ℝ :=
  ∫ x, w x * ((1 / 2 : ℝ) * (∑ i : Fin n, (partialDeriv u i x) ^ 2) + f x * u x)

theorem main :
    (∀ (n : ℕ) (b : Space n → Space n),
      (∃ w : Space n → ℝ, ContDiff ℝ 2 w ∧ (∀ x, 0 < w x) ∧
        ∀ u : Space n → ℝ, ContDiff ℝ 2 u → ∀ x, weighted w u x = withDrift b u x) ↔
      ∃ φ : Space n → ℝ, ContDiff ℝ 2 φ ∧ ∀ x i, b x i = partialDeriv φ i x) ∧
    (∀ (n : ℕ) (w f u v : Space n → ℝ), ContDiff ℝ 2 w → Continuous f →
      ContDiff ℝ 2 u → ContDiff ℝ 2 v → HasCompactSupport u → HasCompactSupport v →
      HasDerivAt (fun t : ℝ => energy w f (fun x => u x + t * v x))
        (∫ x, v x * (w x * f x -
          (∑ i : Fin n, partialDeriv (fun y => w y * partialDeriv u i y) i x))) 0) := by
  sorry

end OMA.S_mo_491243
