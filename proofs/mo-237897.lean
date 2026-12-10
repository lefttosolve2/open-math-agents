import OMAStatements.S_mo_237897
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237897.main) := by
  intro h
  have heq := h (1 / 4) (1 / 4) 1 4 0 (by norm_num) (by norm_num) (by norm_num)
    (fun _ => 0) (fun _ => 0) continuous_const rfl continuous_const
    (by intro t ht; simp) 2 (by norm_num)
  have harg (s : ℝ) : 4 * (1 / 4 * s + 1 * 0) = s := by ring
  simp only [harg] at heq
  have heq' : 1 = Real.exp 1 / (1 + ∫ s in (0 : ℝ)..2, Real.exp s) ^ (2 : ℝ) := by
    norm_num at heq ⊢
    exact heq
  rw [integral_exp, Real.exp_zero, add_sub_cancel, Real.rpow_two,
    pow_two, ← Real.exp_add] at heq'
  norm_num at heq'
  have hlt : Real.exp 1 < Real.exp 4 := Real.exp_lt_exp.mpr (by norm_num)
  have hpos : 0 < Real.exp 4 := Real.exp_pos _
  exact (ne_of_lt ((div_lt_one hpos).mpr hlt)) heq'.symm
