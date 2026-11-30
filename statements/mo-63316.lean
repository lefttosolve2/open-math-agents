import Mathlib

/-!
# Joint Laplace transform of inverse-Wishart diagonal entries

MathOverflow 63316, the Laplace-transform answer of Gérard Letac.
https://mathoverflow.net/a/84577

With Wishart rate matrix A and shape p, the joint Laplace transform is
K(A, diag t, p) / K(A, 0, p). Here K is the integral on the positive definite
cone in the answer. Lebesgue measure uses the upper triangular coordinates.
The normalized Wishart density is inverted and projected to the diagonal.
-/

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_63316

abbrev Upper (n : ℕ) := {ij : Fin n × Fin n // ij.1 ≤ ij.2}

def symmetricMatrix {n : ℕ} (x : Upper n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => x ⟨(min i j, max i j), min_le_max⟩

noncomputable def coneVolume (n : ℕ) : Measure (Upper n → ℝ) :=
  volume.restrict {x | (symmetricMatrix x).PosDef}

noncomputable def weight {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (x : Upper n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(A * symmetricMatrix x).trace) *
    (symmetricMatrix x).det ^ (p - ((n : ℝ) + 1) / 2))

noncomputable def kernel {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (-(A * symmetricMatrix x + B * (symmetricMatrix x)⁻¹).trace) *
    (symmetricMatrix x).det ^ (p - ((n : ℝ) + 1) / 2)) ∂coneVolume n

noncomputable def diagonalLaw {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ) :
    Measure (Fin n → ℝ) :=
  Measure.map (fun x => ((symmetricMatrix x)⁻¹).diag)
    ((kernel A 0 p)⁻¹ • (coneVolume n).withDensity (weight A p))

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ) (t : Fin n → ℝ),
    0 < n → A.PosDef → ((n : ℝ) - 1) / 2 < p → (∀ i, 0 ≤ t i) →
    kernel A 0 p ≠ 0 → kernel A 0 p ≠ ∞ →
    IsProbabilityMeasure (diagonalLaw A p) ∧
    (∫⁻ y, ENNReal.ofReal (Real.exp (-(∑ i, t i * y i))) ∂diagonalLaw A p) =
      kernel A (Matrix.diagonal t) p / kernel A 0 p := by
  sorry

end OMA.S_mo_63316
