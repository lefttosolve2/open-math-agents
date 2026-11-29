import OMAStatements.S_mo_442523
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_442523.main := by
  intro a b N L ε ha hb hε
  refine ⟨Polynomial.C a + Polynomial.C b * Polynomial.X, fun x => by simpa using hε,
    fun j hj => ?_, ?_⟩
  · have h0 : j ≠ 0 := by omega
    have h1 : j ≠ 1 := by omega
    have h1' : (1 : ℕ) ≠ j := by omega
    simp [Polynomial.coeff_C, Polynomial.coeff_X, h0, h1, h1']
  · have e0 : (Polynomial.C a + Polynomial.C b * Polynomial.X).coeff 0 = a := by simp
    have e1 : (Polynomial.C a + Polynomial.C b * Polynomial.X).coeff 1 = b := by
      simp [Polynomial.coeff_C]
    rw [Finset.sum_range_succ, Finset.sum_range_one, e0, e1]
    linarith
