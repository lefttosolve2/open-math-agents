import OMAStatements.S_arxiv_2609_08431
import Mathlib
theorem t_main :
    ∀ (R : Type) [CommRing R] (A B : PowerSeries R),
      PowerSeries.coeff 0 B = 0 → PowerSeries.coeff 1 B = 0 →
        PowerSeries.coeff 2 (A * B) = PowerSeries.constantCoeff A * PowerSeries.coeff 2 B := by
  intro R _ A B h0 h1
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, h0, h1]

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_08431.main := by
  exact t_main
