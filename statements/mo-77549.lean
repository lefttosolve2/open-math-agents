import Mathlib

/-! Source: https://mathoverflow.net/questions/77549 -/

namespace OMA.S_mo_77549

/-- Coordinates of the projection of the all-ones vector onto the image
of a PSD matrix, in an orthonormal eigenbasis. -/
noncomputable def projectedOnes {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (i : Fin n) : ℝ :=
  if hA.1.eigenvalues i = 0 then 0 else
    ∑ j : Fin n, (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) j i

/-- An equivalent test for the matrix class in the question is that a
quadratic function, formed from the eigenvalues and the projected ones
vector, have maximum at most n. The left side is the spectral expression
for the Moore–Penrose quadratic form eᵀ A⁺ e, with zero eigenvalues omitted.
The equivalence holds for every PSD matrix, hence also with entries in [0,1]. -/
theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef),
      let b := projectedOnes hA
      let lam := hA.1.eigenvalues
      (∑ i, b i ^ 2 / lam i) ≤ (n : ℝ) ↔
        ∀ x : Fin n → ℝ, (∑ i, (2 * b i * x i - lam i * x i ^ 2)) ≤ (n : ℝ) := by sorry

end OMA.S_mo_77549
