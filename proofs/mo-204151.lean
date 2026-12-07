import OMAStatements.S_mo_204151
import Mathlib
open Real
open OMA.S_mo_204151

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204151.main) := by
  rintro ⟨v,H⟩
  let t := 1 / (|v|+1)
  have hd : 0 < |v|+1 := by positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := (div_le_iff₀ hd).2 (by linarith [abs_nonneg v])
  have hv : t*v < 2 := by dsimp [t]; rw [one_div_mul_eq_div]; apply (div_lt_iff₀ hd).2; linarith [le_abs_self v, abs_nonneg v]
  have hs : Summable (fun n : ℤ => exp (-((1-0+(n:ℝ)*2)^2)/(4*t))) := by
    apply summable_int_iff_summable_nat_and_neg.2
    constructor <;> apply (summable_nat_add_iff 2).1 <;> apply Summable.of_nonneg_of_le (fun i => (exp_pos _).le) _ summable_exp_neg_nat <;> intro n <;> apply exp_le_exp.2 <;> apply (div_le_iff₀ (by positivity : 0 < 4*t)).2 <;> push_cast <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.2 ht1), sq_nonneg (n:ℝ)]
  have hp : 0 < heat t 1 0 := by
    unfold heat
    apply div_pos _ (by positivity)
    exact hs.tsum_pos (fun i => (exp_pos _).le) 0 (exp_pos _)
  have h := H t ht 1 0
  simp only [mul_zero, cos_zero, mul_one, cos_pi] at h
  have hh := exp_le_exp.1 ((mul_le_mul_iff_left₀ hp).1 h)
  linarith
