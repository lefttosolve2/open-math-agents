import OMAStatements.S_arxiv_2609_08431
import Mathlib

namespace OMA.S_arxiv_2609_08431

lemma solution_aux :
    ∀ (R : Type) [CommRing R] (A B : PowerSeries R),
      PowerSeries.coeff 0 B = 0 → PowerSeries.coeff 1 B = 0 →
        PowerSeries.coeff 2 (A * B) = PowerSeries.constantCoeff A * PowerSeries.coeff 2 B := by
  intro R _ A B hB0 hB1
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
  simp [hB0, hB1, PowerSeries.coeff_zero_eq_constantCoeff]

end OMA.S_arxiv_2609_08431

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_08431.main := OMA.S_arxiv_2609_08431.solution_aux
