import OMAStatements.S_mo_447599
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Real OMA.S_mo_447599

theorem OMA.solution : type_of% @OMA.S_mo_447599.main := by
  intro n m μ F hF hpos s hs
  unfold energy
  rw [← lintegral_finsetSum]
  · apply lintegral_congr
    intro x
    have hn : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have add : (∑ i, x i ^ 2)^(s+m) = (∑ i, x i ^ 2)^s * (∑ i, x i ^ 2)^m := by
      by_cases h : s + m = 0
      · have : (m:ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hm : m = 0 := by exact_mod_cast this
        simp [hm]
      exact Real.rpow_add_natCast' hn h
    rw [add,Fintype.sum_pow,Finset.mul_sum,Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro p _
      rw [mul_assoc]
    · intro p _
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hn _)
        (Finset.prod_nonneg fun _ _ => sq_nonneg _)) (hpos x)
  · intro p _
    apply Measurable.ennreal_ofReal
    fun_prop
