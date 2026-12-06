import OMAReductions.R_Erdos323_erdos_323_parts_ii_R1_H2_R1
import Mathlib

namespace E323H1

lemma key (x F C m k : ℕ) (hk : 0 < k) (hC : 1 ≤ C) (h : x ^ m ≤ C * F ^ k) :
    (x : ℝ) ^ ((m : ℝ) / k) ≤ C * F := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) hk.ne',
    ← Real.rpow_natCast ((x : ℝ) ^ ((m : ℝ) / k)) k, ← Real.rpow_mul (by positivity),
    div_mul_cancel₀ (m : ℝ) hk0, Real.rpow_natCast, mul_pow]
  have h' : ((x ^ m : ℕ) : ℝ) ≤ ((C * F ^ k : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  calc (x : ℝ) ^ m ≤ C * (F : ℝ) ^ k := h'
    _ ≤ (C : ℝ) ^ k * (F : ℝ) ^ k := by
      gcongr
      exact le_self_pow₀ hC1 hk.ne'

end E323H1

open E323H1 in
theorem OMA.solution : OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R1.H1 := by
  intro hyp k m h3 hmk
  obtain ⟨C, X, hC, hX⟩ := hyp k m h3 hmk
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  rw [Filter.eventually_atTop]
  refine ⟨X, fun x hx => ?_⟩
  try dsimp only
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  exact key x _ C m k (by omega) hC (hX x hx)
