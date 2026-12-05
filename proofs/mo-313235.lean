import OMAStatements.S_mo_313235
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_313235.main := by
  intro L hL1 hL2
  have hL : 0 < L := by linarith [Real.pi_pos]
  have h1 : Real.pi / L < 1 := (div_lt_one hL).mpr hL1
  have h0 : 0 < Real.pi / L := div_pos Real.pi_pos hL
  refine ⟨by nlinarith, fun n hn => ?_⟩
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 1 ≤ (n:ℝ) * Real.pi / L := by
    rw [le_div_iff₀ hL]
    nlinarith [Real.pi_pos]
  nlinarith
