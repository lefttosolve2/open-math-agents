import OMAReductions.R_Erdos325_erdos_325_variants_weaker_R2
import Mathlib
open Real Filter in
theorem OMA.solution : OMA.R_Erdos325_erdos_325_variants_weaker_R2.H1 := by
  intro h ε e k hk
  obtain ⟨n,hn⟩:=exists_nat_one_div_lt e
  obtain ⟨C,N,hC⟩:=h k hk (n+1) n.succ_pos
  refine .of_bound C ?_
  filter_upwards [eventually_gt_atTop N] with x hx
  have a:(1:ℝ)≤x:=by norm_cast;omega
  have q:((x:ℝ)^((3/k:ℝ)-1/(n+1)))^((n+1)*k)*x^k=x^(3*(n+1)):=by
    rw [←rpow_natCast,←rpow_mul (by linarith),←rpow_natCast _ k,←rpow_add (by linarith),←rpow_natCast]
    congr 1;push_cast;field_simp;ring
  rw [norm_of_nonneg (by positivity),Real.norm_natCast]
  exact (rpow_le_rpow_of_exponent_le a (by linarith)).trans (le_of_pow_le_pow_left₀ (by simp;omega) (by positivity) (le_of_mul_le_mul_right (q.trans_le (by rw [mul_pow];exact_mod_cast hC x hx.le)) (by positivity)))
