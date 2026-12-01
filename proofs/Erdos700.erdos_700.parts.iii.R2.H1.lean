import OMAReductions.R_Erdos700_erdos_700_parts_iii_R2
import Mathlib
open Real in
theorem OMA.solution:OMA.R_Erdos700_erdos_700_parts_iii_R2.H1:=by
 intro h A a
 have⟨k,b⟩:=exists_nat_ge A
 have⟨C,c⟩:=h k
 refine⟨2^k*C+1,by positivity,fun n p q=>?_⟩
 have l:(1:ℝ)≤Nat.log 2 n:=by exact_mod_cast Nat.log_pos one_lt_two q
 have g:0<log n:=log_pos (by exact_mod_cast q)
 have e:=log_lt_log (by positivity) (Nat.cast_lt.2 (Nat.lt_pow_succ_log_self one_lt_two n))
 simp at e
 have r:=(rpow_le_rpow g.le (by nlinarith[log_two_lt_d9]:log n≤2*Nat.log 2 n) a.le).trans (rpow_le_rpow_of_exponent_le (by linarith) b)
 rw[rpow_natCast,mul_pow,le_div_iff₀ (by positivity)]at*
 nlinarith[mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (Erdos700.f n)),mul_le_mul_of_nonneg_left (by exact_mod_cast c n p q:(Erdos700.f n:ℝ)*Nat.log 2 n^k≤C*n) (pow_nonneg zero_le_two k)]
