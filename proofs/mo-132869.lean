import OMAStatements.S_mo_132869
import Mathlib

open OMA.S_mo_132869


theorem OMA.solution : type_of% @OMA.S_mo_132869.main := by
  refine ⟨fun h => ?_, ?_⟩
  · have h2 : Summable (fun n : ℕ => 1 / ((n:ℝ) + 1)) := by
      refine (h.mul_left Real.pi).of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      have hs : Real.sqrt (1 + (Real.pi*n)^2) ≤ Real.pi * (n+1) :=
        (Real.sqrt_le_sqrt (by
          have hp : 1 ≤ Real.pi^2 := by nlinarith [Real.pi_gt_three]
          nlinarith [hp, mul_nonneg (sq_nonneg Real.pi) (Nat.cast_nonneg n : (0:ℝ) ≤ n)])).trans_eq
          (Real.sqrt_sq (by positivity))
      calc 1/((n:ℝ)+1) = Real.pi / (Real.pi * (n+1)) := by field_simp
        _ ≤ Real.pi * (1 / Real.sqrt (1 + (Real.pi*n)^2)) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_left Real.pi_pos.le (Real.sqrt_pos.mpr (by positivity)) hs
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using h2))
  · rw [← summable_nat_add_iff 1]
    have h1 := (summable_nat_add_iff 1).mpr ((Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    have hp : 1 ≤ Real.pi^2 := by nlinarith [Real.pi_gt_three]
    nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg ((n:ℝ)+1))]
