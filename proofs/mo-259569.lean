import OMAStatements.S_mo_259569
import Mathlib

open Filter Topology

theorem OMA.step259569 (n : ℕ) :
    (2 : ℝ) ^ (n + 1) * Real.sin (Real.pi / 2 ^ (n + 1)) * (1 - Real.cos (Real.pi / 2 ^ (n + 1)))
      = (2 : ℝ) ^ (n + 1) * Real.sin (Real.pi / 2 ^ (n + 1))
        - (2 : ℝ) ^ n * Real.sin (Real.pi / 2 ^ n) := by
  have hθ : Real.pi / 2 ^ n = 2 * (Real.pi / 2 ^ (n + 1)) := by
    rw [pow_succ]
    field_simp
  rw [hθ, Real.sin_two_mul, pow_succ]
  ring

theorem OMA.lim259569 :
    Tendsto (fun N : ℕ => (2 : ℝ) ^ N * Real.sin (Real.pi / 2 ^ N)) atTop (𝓝 Real.pi) := by
  have hx : Tendsto (fun N : ℕ => Real.pi / (2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hx' : Tendsto (fun N : ℕ => Real.pi / (2 : ℝ) ^ N) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hx, Eventually.of_forall fun N =>
      div_ne_zero Real.pi_ne_zero (pow_ne_zero _ two_ne_zero)⟩
  have hs := (Real.hasDerivAt_sin 0).tendsto_slope_zero.comp hx'
  have hmul := hs.const_mul Real.pi
  rw [Real.cos_zero, mul_one] at hmul
  refine hmul.congr fun N => ?_
  simp only [Function.comp_apply, zero_add, Real.sin_zero, sub_zero, smul_eq_mul]
  have h2 : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_259569.main := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (2 : ℝ) ^ (n + 1) * Real.sin (Real.pi / 2 ^ (n + 1))
        * (1 - Real.cos (Real.pi / 2 ^ (n + 1))) = (2 : ℝ) ^ N * Real.sin (Real.pi / 2 ^ N) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih, OMA.step259569]; ring
    simp only [hpart]
    exact OMA.lim259569
  · intro n
    have hpos : 0 ≤ Real.pi / 2 ^ (n + 1) := by positivity
    have hle : Real.pi / 2 ^ (n + 1) ≤ Real.pi := by
      apply div_le_self Real.pi_pos.le
      exact one_le_pow₀ (by norm_num)
    have hsin : 0 ≤ Real.sin (Real.pi / 2 ^ (n + 1)) := Real.sin_nonneg_of_nonneg_of_le_pi hpos hle
    have hcos : 0 ≤ 1 - Real.cos (Real.pi / 2 ^ (n + 1)) := by
      linarith [Real.cos_le_one (Real.pi / 2 ^ (n + 1))]
    positivity
