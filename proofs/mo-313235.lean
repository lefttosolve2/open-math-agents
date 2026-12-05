import OMAStatements.S_mo_313235
import Mathlib

/-!
Since 0 < π < L, the ratio π/L lies in (0,1), so its square is below 1. For n ≥ 2,
nπ ≥ 2π > L, so nπ/L ≥ 1 and its square is at least 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_313235.main := by
  intro L h1 h2
  have hpi := Real.pi_pos
  have hL : 0 < L := by linarith
  refine ⟨?_, fun n hn => ?_⟩
  · have a : Real.pi / L < 1 := (div_lt_one hL).mpr h1
    have b : 0 < Real.pi / L := div_pos hpi hL
    nlinarith
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have c : 1 ≤ (n : ℝ) * Real.pi / L := by
      rw [le_div_iff₀ hL]
      nlinarith
    nlinarith
