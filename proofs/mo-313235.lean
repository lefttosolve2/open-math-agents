import OMAStatements.S_mo_313235
import Mathlib

open scoped BigOperators

 theorem OMA.solution : type_of% @OMA.S_mo_313235.main := by
  intro L hLpi hL2pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hL : 0 < L := lt_trans hpi hLpi
  have hxpos : 0 < Real.pi / L := div_pos hpi hL
  have hxlt : Real.pi / L < 1 := (div_lt_iff₀ hL).2 (by linarith)
  constructor
  · nlinarith
  · intro n hn
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have htwolt : (1 : ℝ) < 2 * (Real.pi / L) := by
      field_simp
      assumption
    have hmono : 2 * (Real.pi / L) ≤ (n : ℝ) * (Real.pi / L) := by
      nlinarith
    have hbig : 1 < (n : ℝ) * (Real.pi / L) := lt_of_lt_of_le htwolt hmono
    have heq : ((n : ℝ) * Real.pi) / L = (n : ℝ) * (Real.pi / L) := by
      ring
    rw [heq]
    nlinarith
