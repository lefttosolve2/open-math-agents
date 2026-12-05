import OMAReductions.R_Erdos241_erdos_241_R2
import Mathlib

-- READY step Erdos241.erdos_241.R2.H1 | PR 116869 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3s12x

lemma dist_bound (g f : ℝ) (k : ℕ) (hg : 0 ≤ g) (hf : 0 ≤ f)
    (h1 : (k : ℝ) ^ 3 * g ^ 3 ≤ ((k : ℝ) + 1) ^ 3 * f ^ 3)
    (h2 : ((k : ℝ) + 1) ^ 3 * f ^ 3 ≤ ((k : ℝ) + 2) ^ 3 * g ^ 3) :
    |f - g| * ((k : ℝ) + 1) ≤ g := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have a1 : (k : ℝ) * g ≤ ((k : ℝ) + 1) * f := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
    rw [mul_pow, mul_pow]; exact h1
  have a2 : ((k : ℝ) + 1) * f ≤ ((k : ℝ) + 2) * g := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).1 ?_
    rw [mul_pow, mul_pow]; exact h2
  rcases abs_cases (f - g) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith

lemma choose_k (c : ℝ) (hc : 0 < c) : ∃ k : ℕ, 1 / ((k : ℝ) + 1) ≤ c := by
  refine ⟨⌈1 / c⌉₊, ?_⟩
  have h1 : 1 / c ≤ ⌈1 / c⌉₊ := Nat.le_ceil _
  have hpos : (0 : ℝ) < (⌈1 / c⌉₊ : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hpos]
  have : 1 ≤ c * (⌈1 / c⌉₊ : ℝ) := by
    have := mul_le_mul_of_nonneg_left h1 hc.le
    rwa [mul_one_div_cancel hc.ne'] at this
  nlinarith

end LB3s12x

open Filter Asymptotics in
theorem OMA.solution : OMA.R_Erdos241_erdos_241_R2.H1 := by
  intro H
  show IsLittleO atTop _ _
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨k, hk⟩ := LB3s12x.choose_k c hc
  obtain ⟨M, hM⟩ := H k
  rw [eventually_atTop]
  refine ⟨M, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hM N hN
  have hg : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hg3 : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have h1' : (k : ℝ) ^ 3 * ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 ≤ ((k : ℝ) + 1) ^ 3 * (Erdos241.f N 3 : ℝ) ^ 3 := by
    rw [hg3]; exact_mod_cast h1
  have h2' : ((k : ℝ) + 1) ^ 3 * (Erdos241.f N 3 : ℝ) ^ 3 ≤ ((k : ℝ) + 2) ^ 3 * ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
    rw [hg3]; exact_mod_cast h2
  have := LB3s12x.dist_bound _ _ k hg (Nat.cast_nonneg _) h1' h2'
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hg]
  have h3 : |(Erdos241.f N 3 : ℝ) - (N : ℝ) ^ ((1 : ℝ) / 3)| ≤ (N : ℝ) ^ ((1 : ℝ) / 3) / ((k : ℝ) + 1) := by
    rw [le_div_iff₀ hk1]; exact this
  refine h3.trans ?_
  rw [div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right hk hg
