import Mathlib

open MeasureTheory

namespace OMA.S_mo_423694

noncomputable section

abbrev Matrices (L : ℕ) := Matrix.unitaryGroup (Fin L) ℂ

instance (L : ℕ) : MeasurableSpace (Matrices L) := borel _
instance (L : ℕ) : BorelSpace (Matrices L) := ⟨rfl⟩

/-- The mass of row i in the first N columns of the unitary matrix U. -/
def mass {L : ℕ} (N : ℕ) (i : Fin L) (U : Matrices L) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < N), ‖U i j‖ ^ 2

/-- For L=2N, use target 3/4 on row i, 1/4 on row j, and 1/2 elsewhere.
The weights printed in the question for this profile are 4L/3, -4L/3, and zero. -/
def weight {L : ℕ} (N : ℕ) (i j : Fin L) (U : Matrices L) : ℝ :=
  Real.exp (-(4 * (L : ℝ) / 3) * (mass N i U - mass N j U))

/-- Row mass under the normalized biased Haar ensemble. -/
def biasedMean {L : ℕ} (N : ℕ) (i j k : Fin L) (μ : Measure (Matrices L)) : ℝ :=
  (∫ U, mass N k U * weight N i j U ∂μ) / ∫ U, weight N i j U ∂μ

/-- For even dimensions and the indicated admissible target profile, the proposed weights
miss the two prescribed expectations by a combined error of at least 1/2, uniformly in N. -/
theorem main :
    ∀ (N : ℕ) (i j : Fin (2 * N)) (_ : i ≠ j)
      (μ : Measure (Matrices (2 * N))) [IsProbabilityMeasure μ]
      [MeasurableMul (Matrices (2 * N))] [Measure.IsMulLeftInvariant μ],
      (1 / 2 : ℝ) ≤ |biasedMean N i j i μ - 3 / 4| + |biasedMean N i j j μ - 1 / 4| := by
  sorry

end

end OMA.S_mo_423694
