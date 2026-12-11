import Mathlib

/-!
# Ricci contractions of the two weighted curvature tensors

Yi Li, *Local curvature estimates for the Ricci-harmonic flow*,
equations (5.3), (5.5) and (5.6), including the two Ricci formulas
immediately following (5.5).
https://arxiv.org/abs/1810.09760

In an orthonormal frame the Li and Wylie–Yeroshkin curvature tensors
are given by (5.4) and (5.2). Contracting them gives the two weighted
Ricci tensors, as well as the second Wylie–Yeroshkin contraction.
Here H and u are the components of the Hessian and differential.
-/

namespace OMA.S_arxiv_1810_09760

open scoped BigOperators

def metric {n : ℕ} (i j : Fin n) : ℝ := if i = j then 1 else 0

def liCurvature {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (u : Fin n → ℝ) (i j k l : Fin n) : ℝ :=
  R i j k l - u i * u k * metric j l - u i * u j * metric k l

def wyCurvature {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (H : Fin n → Fin n → ℝ) (u : Fin n → ℝ) (i j k l : Fin n) : ℝ :=
  R i j k l + H j k * metric i l - H i k * metric j l +
    u j * u k * metric i l - u i * u k * metric j l

def ricci {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℝ) (j k : Fin n) : ℝ :=
  ∑ i, R i j k i

theorem main : ∀ (n : ℕ) (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (H : Fin n → Fin n → ℝ) (u : Fin n → ℝ),
    (∀ i j k, R j i i k = R i j k i) → ∀ j k : Fin n,
    ricci (liCurvature R u) j k = ricci R j k - 2 * u j * u k ∧
    ricci (wyCurvature R H u) j k =
      ricci R j k + ((n : ℝ) - 1) * H j k + ((n : ℝ) - 1) * u j * u k ∧
    (∑ i, wyCurvature R H u j i i k) =
      ricci R j k + ((∑ i, H i i) + (∑ i, u i ^ 2)) * metric j k -
        H j k - u j * u k := by
  sorry

end OMA.S_arxiv_1810_09760
