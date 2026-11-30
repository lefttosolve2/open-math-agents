import OMAStatements.S_mo_67553
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_67553.main := by
  constructor
  · intro R _ fx gx a b
    ring
  · intro n hn f g
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    simp_rw [sub_mul, mul_sub]
    simp only [Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    field_simp
    ring
