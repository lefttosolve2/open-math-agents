import OMAReductions.R_Erdos241_erdos_241_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos241_erdos_241_R2.H1 := by
  intro h
  unfold Asymptotics.IsEquivalent
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  obtain ⟨M, hM⟩ := h k
  rw [Filter.eventually_atTop]
  refine ⟨M, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hM N hN
  set x : ℝ := (Erdos241.f N 3 : ℝ) with hx
  set y : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3) with hydef
  have hy0 : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hy3 : y ^ 3 = (N : ℝ) := by
    rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have h1' : (k : ℝ) ^ 3 * N ≤ ((k : ℝ) + 1) ^ 3 * x ^ 3 := by
    rw [hx]; exact_mod_cast h1
  have h2' : ((k : ℝ) + 1) ^ 3 * x ^ 3 ≤ ((k : ℝ) + 2) ^ 3 * N := by
    rw [hx]; exact_mod_cast h2
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have l1 : (k * y) ^ 3 ≤ ((k + 1) * x) ^ 3 := by
    rw [mul_pow, mul_pow, hy3]; exact h1'
  have l2 : ((k + 1) * x) ^ 3 ≤ ((k + 2) * y) ^ 3 := by
    rw [mul_pow, mul_pow, hy3]; exact h2'
  have m1 : (k : ℝ) * y ≤ (k + 1) * x :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp l1
  have m2 : ((k : ℝ) + 1) * x ≤ (k + 2) * y :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp l2
  have hck : 1 < c * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hc] at hk
    nlinarith
  simp only [Pi.sub_apply]
  rw [← hx, ← hydef, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hy0, abs_le]
  constructor
  · nlinarith [mul_nonneg hy0 (le_of_lt (sub_pos.mpr hck))]
  · nlinarith [mul_nonneg hy0 (le_of_lt (sub_pos.mpr hck))]
