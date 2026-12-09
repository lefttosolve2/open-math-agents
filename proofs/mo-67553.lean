import OMAStatements.S_mo_67553
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_67553.main := by
  refine ⟨fun R _ fx gx a b => by ring, ?_⟩
  intro n hn f g
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring
