import Mathlib

/-!
# The triangular factor of Gaussian QR decomposition

Source: https://mathoverflow.net/questions/338156
Credit: @romechenko

The rectangular Gaussian input has n rows and k columns, with k ≤ n.
The positive-diagonal triangular factor has independent upper entries.
Each entry strictly above the diagonal is standard normal. A diagonal
entry is the Euclidean norm of n - i standard normals in zero-based
row i. This family is independent of the orthonormal factor.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OMA.S_mo_338156

local instance matrixMeasurable (ι κ : Type*) : MeasurableSpace (Matrix ι κ ℝ) :=
  inferInstanceAs (MeasurableSpace (ι → κ → ℝ))

abbrev Upper (k : ℕ) := {ij : Fin k × Fin k // ij.1 ≤ ij.2}

noncomputable def gaussianMatrix (n k : ℕ) : Measure (Matrix (Fin n) (Fin k) ℝ) :=
  Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin k => gaussianReal 0 1

noncomputable def chi (r : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin r => gaussianReal 0 1).map
    (fun z => Real.sqrt (∑ i, (z i) ^ 2))

noncomputable def triangularLaw (n k : ℕ) : Measure (Upper k → ℝ) :=
  Measure.pi fun ij : Upper k =>
    if ij.val.1 = ij.val.2 then chi (n - ij.val.1.val) else gaussianReal 0 1

def upperEntries {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) : Upper k → ℝ :=
  fun ij => R ij.val.1 ij.val.2

def IsQR {n k : ℕ} (X Q : Matrix (Fin n) (Fin k) ℝ) (R : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  Q.transpose * Q = 1 ∧ Q * R = X ∧
  (∀ i j, j < i → R i j = 0) ∧ (∀ i, 0 < R i i)

theorem main :
    ∀ n k : ℕ, k ≤ n →
      ∃ (Q : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin n) (Fin k) ℝ)
        (R : Matrix (Fin n) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ),
      Measurable Q ∧ Measurable R ∧
      (∀ᵐ X ∂(gaussianMatrix n k), IsQR X (Q X) (R X)) ∧
      (gaussianMatrix n k).map (fun X => (Q X, upperEntries (R X))) =
        ((gaussianMatrix n k).map Q).prod (triangularLaw n k) := by
  sorry

end OMA.S_mo_338156
