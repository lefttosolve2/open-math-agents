import OMAStatements.S_arxiv_2611_02025
import Mathlib

/-!
Proof of arxiv-2611.02025. Put `t = a/√2`, so `t² = a²/2`, `2t = √2 a` and `a/2 < t < a`.
Then `F(t, z) = t + z + max(t² - z², 0)/max(z, a/2)`. For `z ≥ t` this is `t + z ≥ 2t`; for
`a/2 ≤ z < t` it is `t + t²/z ≥ 2t`; for `z < a/2` it is `t + z + (a² - 2z²)/a ≥ 2t` because
`z(a - 2z) ≥ 0` and `a ≥ t`. At `z = t` the value is `2t`. For `Φ₁`, with `r = √(a² - z²)`,
`(z + r)² ≤ 2(z² + r²) = 2a²`, with equality at `z = t` where `r = t`.
-/

open OMA.S_arxiv_2611_02025

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02025.main := by
  intro ε hε a
  have ha : 0 < a := Real.sqrt_pos.2 (by linarith)
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  set t := a / Real.sqrt 2 with ht
  have h2t : Real.sqrt 2 * a = 2 * t := by
    rw [ht]; field_simp; nlinarith
  have ht2 : t ^ 2 = a ^ 2 / 2 := by
    rw [ht, div_pow, hs]
  have ht0 : 0 < t := by positivity
  have hta : a / 2 < t := by nlinarith
  have hat : t < a := by nlinarith
  have hFt : F a t t = Real.sqrt 2 * a := by
    unfold F
    have : a ^ 2 - t ^ 2 - t ^ 2 = 0 := by rw [ht2]; ring
    rw [this, max_self, zero_div, add_zero, h2t]; ring
  have hΦ : Φ₁ a t = Real.sqrt 2 * a := by
    unfold Φ₁
    have : a ^ 2 - t ^ 2 = t ^ 2 := by rw [ht2]; ring
    rw [this, Real.sqrt_sq ht0.le, h2t]; ring
  refine ⟨⟨⟨t, Set.mem_Ici.2 ht0.le, hFt⟩, ?_⟩, hFt, ⟨⟨t, ⟨ht0.le, hat.le⟩, hΦ⟩, ?_⟩, hΦ⟩
  · rintro y ⟨z, hz, rfl⟩
    rw [Set.mem_Ici] at hz
    rw [h2t]
    show 2 * t ≤ t + z + max (a ^ 2 - t ^ 2 - z ^ 2) 0 / max z (a / 2)
    have hnum : a ^ 2 - t ^ 2 - z ^ 2 = t ^ 2 - z ^ 2 := by rw [ht2]; ring
    rw [hnum]
    rcases le_or_gt t z with h1 | h1
    · have hq : 0 ≤ max (t ^ 2 - z ^ 2) 0 / max z (a / 2) :=
        div_nonneg (le_max_right _ _) (le_trans (by positivity) (le_max_right _ _))
      linarith
    · rw [max_eq_left (by nlinarith : (0 : ℝ) ≤ t ^ 2 - z ^ 2)]
      rcases le_or_gt (a / 2) z with h2 | h2
      · rw [max_eq_left h2]
        have hz0 : 0 < z := by linarith
        have : t - z ≤ (t ^ 2 - z ^ 2) / z := by
          rw [le_div_iff₀ hz0]; nlinarith
        linarith
      · rw [max_eq_right h2.le]
        have : t - z ≤ (t ^ 2 - z ^ 2) / (a / 2) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [mul_nonneg hz (by linarith : (0 : ℝ) ≤ a - 2 * z)]
        linarith
  · rintro y ⟨z, ⟨hz0, hza⟩, rfl⟩
    unfold Φ₁
    set r := Real.sqrt (a ^ 2 - z ^ 2) with hr
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = a ^ 2 - z ^ 2 := Real.sq_sqrt (by nlinarith)
    have hsa : 0 ≤ Real.sqrt 2 * a := by positivity
    have hsq : (Real.sqrt 2 * a) ^ 2 = 2 * a ^ 2 := by rw [mul_pow, hs]
    by_contra hlt
    push_neg at hlt
    have := mul_lt_mul'' hlt hlt hsa hsa
    nlinarith [sq_nonneg (z - r)]
