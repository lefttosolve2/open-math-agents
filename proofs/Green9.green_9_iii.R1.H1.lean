import OMAReductions.R_Green9_green_9_iii_R1
import Mathlib

-- READY step Green9.green_9_iii.R1.H1 | PR 115129 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3s7x

theorem key (r C k : ℕ) (hk : 0 < k) (y : ℝ) (hy : 0 < y)
    (h : (r : ℝ) ^ k * y ≤ (C : ℝ) ^ k * y ^ k) :
    (r : ℝ) ≤ C * y ^ ((1 : ℝ) - 1 / k) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set s := y ^ ((1 : ℝ) - 1 / k) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hy.le _
  have h1 : s ^ k * y = y ^ k := by
    have e1 : s ^ k = y ^ ((k : ℝ) - 1) := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hy.le]
      congr 1
      field_simp
    rw [e1, Real.rpow_sub_one hy.ne', Real.rpow_natCast]
    field_simp
  have h2 : (r : ℝ) ^ k * y ≤ ((C : ℝ) * s) ^ k * y := by
    rw [mul_pow, mul_assoc, h1]; exact h
  have h3 : (r : ℝ) ^ k ≤ ((C : ℝ) * s) ^ k := le_of_mul_le_mul_right h2 hy
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hk.ne').1 h3

end LB3s7x

theorem OMA.solution : OMA.R_Green9_green_9_iii_R1.H1 := by
  rintro ⟨k, C, N₀, hk, h⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / k, by positivity, ?_⟩
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn => ?_⟩
  have hy : (0 : ℝ) < 5 ^ n := by positivity
  have h' : (((Finset.univ : Finset (𝔽₅ n)).maxAPFreeCard 4 : ℕ) : ℝ) ^ k * (5 : ℝ) ^ n ≤
      (C : ℝ) ^ k * ((5 : ℝ) ^ n) ^ k := by exact_mod_cast h n hn
  have := LB3s7x.key _ C k hk _ hy h'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (Real.rpow_nonneg hy.le _)]
  exact this
