import OMAStatements.S_mo_306278
import Mathlib

/-!
Pick a, b with 1 + 2π cos(2π a) = 0 and √2 + 2π cos(2π b) = 0 (arccos). The sequence
x n = (a - ⌊√2 n⌋, b + n) has gradient identically zero, F (x n) stays bounded since
√2 n - ⌊√2 n⌋ ∈ [0, 1), but the second coordinate tends to +∞, so no subsequence converges.
-/

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_306278.main := by
  intro hPS
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hc : 2 * Real.pi ≠ 0 := by positivity
  have hcp : 0 < 2 * Real.pi := by positivity
  have hs2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  obtain ⟨a, ha⟩ : ∃ a : ℝ, 1 + 2 * Real.pi * Real.cos (2 * Real.pi * a) = 0 := by
    refine ⟨Real.arccos (-1 / (2 * Real.pi)) / (2 * Real.pi), ?_⟩
    have e : 2 * Real.pi * (Real.arccos (-1 / (2 * Real.pi)) / (2 * Real.pi))
        = Real.arccos (-1 / (2 * Real.pi)) := by field_simp
    have h1 : -1 ≤ -1 / (2 * Real.pi) := by
      rw [le_div_iff₀ hcp]; linarith
    have h2 : -1 / (2 * Real.pi) ≤ 1 := by
      rw [div_le_iff₀ hcp]; linarith
    rw [e, Real.cos_arccos h1 h2]
    linear_combination -(mul_inv_cancel₀ hc)
  obtain ⟨b, hb⟩ : ∃ b : ℝ, Real.sqrt 2 + 2 * Real.pi * Real.cos (2 * Real.pi * b) = 0 := by
    refine ⟨Real.arccos (-(Real.sqrt 2) / (2 * Real.pi)) / (2 * Real.pi), ?_⟩
    have e : 2 * Real.pi * (Real.arccos (-(Real.sqrt 2) / (2 * Real.pi)) / (2 * Real.pi))
        = Real.arccos (-(Real.sqrt 2) / (2 * Real.pi)) := by field_simp
    have h1 : -1 ≤ -(Real.sqrt 2) / (2 * Real.pi) := by
      rw [le_div_iff₀ hcp]; linarith
    have h2 : -(Real.sqrt 2) / (2 * Real.pi) ≤ 1 := by
      rw [div_le_iff₀ hcp]; linarith
    rw [e, Real.cos_arccos h1 h2]
    linear_combination (-(Real.sqrt 2)) * (mul_inv_cancel₀ hc)
  have hgrad : ∀ n : ℕ, OMA.S_mo_306278.gradF
      (a - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ), b + (n : ℝ)) = 0 := by
    intro n
    have e1 : 2 * Real.pi * (a - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ))
        = 2 * Real.pi * a - ((⌊Real.sqrt 2 * (n : ℝ)⌋ : ℤ) : ℝ) * (2 * Real.pi) := by ring
    have e2 : 2 * Real.pi * (b + (n : ℝ)) = 2 * Real.pi * b + (n : ℝ) * (2 * Real.pi) := by ring
    show (1 + 2 * Real.pi * Real.cos (2 * Real.pi * (a - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ))),
      Real.sqrt 2 + 2 * Real.pi * Real.cos (2 * Real.pi * (b + (n : ℝ)))) = 0
    rw [e1, e2, Real.cos_sub_int_mul_two_pi, Real.cos_add_nat_mul_two_pi, ha, hb]
    exact Prod.mk_zero_zero
  have hbound : ∀ n : ℕ, |OMA.S_mo_306278.F
      (a - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ), b + (n : ℝ))| ≤ |a| + Real.sqrt 2 * |b| + 3 := by
    intro n
    show |(a - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)) + Real.sqrt 2 * (b + (n : ℝ))
      + Real.sin (2 * Real.pi * (a - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)))
      + Real.sin (2 * Real.pi * (b + (n : ℝ)))| ≤ |a| + Real.sqrt 2 * |b| + 3
    have f1 := Int.floor_le (Real.sqrt 2 * (n : ℝ))
    have f2 := Int.lt_floor_add_one (Real.sqrt 2 * (n : ℝ))
    have s1 := Real.sin_le_one (2 * Real.pi * (a - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)))
    have s2 := Real.neg_one_le_sin (2 * Real.pi * (a - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ)))
    have s3 := Real.sin_le_one (2 * Real.pi * (b + (n : ℝ)))
    have s4 := Real.neg_one_le_sin (2 * Real.pi * (b + (n : ℝ)))
    have a1 := le_abs_self a
    have a2 := neg_abs_le a
    have b1 := mul_le_mul_of_nonneg_left (le_abs_self b) hs0
    have b2 := mul_le_mul_of_nonneg_left (neg_abs_le b) hs0
    have e : Real.sqrt 2 * (b + (n : ℝ)) = Real.sqrt 2 * b + Real.sqrt 2 * (n : ℝ) := by ring
    have e' : Real.sqrt 2 * -|b| = -(Real.sqrt 2 * |b|) := by ring
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨φ, hφ, y, hy⟩ := hPS (fun n : ℕ => (a - (⌊Real.sqrt 2 * (n : ℝ)⌋ : ℝ), b + (n : ℝ)))
    ⟨_, hbound⟩ (by simp only [hgrad]; exact tendsto_const_nhds)
  have h2 := (continuous_snd.tendsto y).comp hy
  have h3 : Filter.Tendsto (fun n : ℕ => b + ((φ n : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left Filter.atTop b
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  exact not_tendsto_nhds_of_tendsto_atTop h3 y.2 h2
