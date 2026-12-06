import OMAStatements.S_mo_438057
import Mathlib

/-!
Write the profile as `c / 2 * (r ^ 2 / (c + 2 r))`. The function `r ^ 2 / (c + 2 r)` is
nondecreasing on the nonnegative reals and satisfies the convexity inequality there (a
Cauchy-Schwarz computation), and `y ↦ ‖A y‖` is convex, which gives the first claim. For the
bound, convexity and `V 0 = 0` give `V y ≥ V (t y) / t` for `0 < t ≤ 1`, hence
`V y ≥ t ‖A y‖ ^ 2 / 2 - t ^ 2 ‖y‖ ^ 3 / 6`. Taking `t = 1` when `‖A y‖ ≤ 2 c` and
`t = 3 c / (2 ‖A y‖)` otherwise, and using `c ‖y‖ ^ 3 ≤ ‖A y‖ ^ 3`, yields the profile bound.
-/

private lemma mo_438057_profile (c r : ℝ) :
    OMA.S_mo_438057.profile c r = c / 2 * (r ^ 2 / (c + 2 * r)) := by
  unfold OMA.S_mo_438057.profile
  exact mul_div_mul_comm c (r ^ 2) 2 (c + 2 * r)

private lemma mo_438057_mono (c r r' : ℝ) (hc : 0 < c) (hr : 0 ≤ r) (hrr' : r ≤ r') :
    r ^ 2 / (c + 2 * r) ≤ r' ^ 2 / (c + 2 * r') := by
  have hr' : 0 ≤ r' := hr.trans hrr'
  have hs : 0 < c + 2 * r := by linarith
  have hs' : 0 < c + 2 * r' := by linarith
  rw [div_le_div_iff₀ hs hs']
  nlinarith [mul_nonneg (mul_nonneg hc.le (sub_nonneg.2 hrr')) (add_nonneg hr' hr),
    mul_nonneg (mul_nonneg hr hr') (sub_nonneg.2 hrr')]

private lemma mo_438057_conv (s1 s2 r1 r2 a b : ℝ) (hs1 : 0 < s1) (hs2 : 0 < s2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hS : 0 < a * s1 + b * s2) :
    (a * r1 + b * r2) ^ 2 / (a * s1 + b * s2) ≤ a * (r1 ^ 2 / s1) + b * (r2 ^ 2 / s2) := by
  rw [← mul_div_assoc, ← mul_div_assoc, div_add_div _ _ hs1.ne' hs2.ne',
    div_le_div_iff₀ hS (mul_pos hs1 hs2)]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (r1 * s2 - r2 * s1))]

private lemma mo_438057_real (c a m v : ℝ) (hc : 0 < c) (ha0 : 0 ≤ a) (hm0 : 0 ≤ m)
    (hAm : c * m ^ 3 ≤ a ^ 3)
    (key : ∀ t : ℝ, 0 < t → t ≤ 1 → t * a ^ 2 / 2 - t ^ 2 * m ^ 3 / 6 ≤ v) :
    c * a ^ 2 / (2 * (c + 2 * a)) ≤ v := by
  have hden : 0 < 2 * (c + 2 * a) := by linarith
  rw [div_le_iff₀ hden]
  have hm3 : 0 ≤ m ^ 3 := pow_nonneg hm0 3
  have ha3 : 0 ≤ a ^ 3 := pow_nonneg ha0 3
  rcases le_or_gt a (2 * c) with h2c | h2c
  · have k1 := key 1 one_pos le_rfl
    have P1 := mul_le_mul_of_nonneg_right k1 hden.le
    have P2 := mul_nonneg hm3 (sub_nonneg.2 h2c)
    nlinarith [P1, P2, hAm, ha3]
  · have h2a : 0 < 2 * a := by linarith
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 3 * c / (2 * a) := ⟨_, rfl⟩
    have ht0 : 0 < t := by
      rw [ht]
      exact div_pos (by linarith) h2a
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one h2a]
      linarith
    have hta : t * (2 * a) = 3 * c := by
      rw [ht]
      exact div_mul_cancel₀ _ h2a.ne'
    have kt := key t ht0 ht1
    have hq : c * (t ^ 2 * m ^ 3) ≤ c * (9 * c * a / 4) :=
      calc c * (t ^ 2 * m ^ 3) = t ^ 2 * (c * m ^ 3) := by ring
        _ ≤ t ^ 2 * a ^ 3 := mul_le_mul_of_nonneg_left hAm (sq_nonneg t)
        _ = (t * (2 * a)) ^ 2 * a / 4 := by ring
        _ = c * (9 * c * a / 4) := by rw [hta]; ring
    have hq' : t ^ 2 * m ^ 3 ≤ 9 * c * a / 4 := le_of_mul_le_mul_left hq hc
    have hta2 : t * a ^ 2 = 3 * c * a / 2 := by
      have e : t * a ^ 2 = t * (2 * a) * a / 2 := by ring
      rw [e, hta]
    have hV8 : 3 * c * a / 8 ≤ v := by linarith
    have P := mul_le_mul_of_nonneg_right hV8 hden.le
    nlinarith [P, mul_nonneg (mul_nonneg hc.le hc.le) ha0, mul_nonneg hc.le (sq_nonneg a)]

theorem OMA.solution : type_of% @OMA.S_mo_438057.main := by
  intro n A c V hc hA hV0 hVconv hVlow
  constructor
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    show OMA.S_mo_438057.profile c ‖A (a • x + b • y)‖ ≤
      a * OMA.S_mo_438057.profile c ‖A x‖ + b * OMA.S_mo_438057.profile c ‖A y‖
    rw [mo_438057_profile, mo_438057_profile, mo_438057_profile]
    have hN : ‖A (a • x + b • y)‖ ≤ a * ‖A x‖ + b * ‖A y‖ := by
      have e : ‖a • A x‖ + ‖b • A y‖ = a * ‖A x‖ + b * ‖A y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      rw [map_add, map_smul, map_smul]
      exact (norm_add_le _ _).trans e.le
    have h1 := mo_438057_mono c _ _ hc (norm_nonneg (A (a • x + b • y))) hN
    have hs1 : 0 < c + 2 * ‖A x‖ := by linarith [norm_nonneg (A x)]
    have hs2 : 0 < c + 2 * ‖A y‖ := by linarith [norm_nonneg (A y)]
    have hSeq : c + 2 * (a * ‖A x‖ + b * ‖A y‖) =
        a * (c + 2 * ‖A x‖) + b * (c + 2 * ‖A y‖) := by
      linear_combination (-c) * hab
    have hS : 0 < a * (c + 2 * ‖A x‖) + b * (c + 2 * ‖A y‖) := by
      rw [← hSeq]
      linarith [mul_nonneg ha (norm_nonneg (A x)), mul_nonneg hb (norm_nonneg (A y))]
    have h2 := mo_438057_conv _ _ ‖A x‖ ‖A y‖ a b hs1 hs2 ha hb hS
    rw [← hSeq] at h2
    have h3 := h1.trans h2
    calc c / 2 * (‖A (a • x + b • y)‖ ^ 2 / (c + 2 * ‖A (a • x + b • y)‖))
        ≤ c / 2 * (a * (‖A x‖ ^ 2 / (c + 2 * ‖A x‖)) +
            b * (‖A y‖ ^ 2 / (c + 2 * ‖A y‖))) :=
          mul_le_mul_of_nonneg_left h3 (half_pos hc).le
      _ = a * (c / 2 * (‖A x‖ ^ 2 / (c + 2 * ‖A x‖))) +
            b * (c / 2 * (‖A y‖ ^ 2 / (c + 2 * ‖A y‖))) := by ring
  · intro y
    show c * ‖A y‖ ^ 2 / (2 * (c + 2 * ‖A y‖)) ≤ V y
    refine mo_438057_real c ‖A y‖ ‖y‖ (V y) hc (norm_nonneg _) (norm_nonneg _) (hA y) ?_
    intro t ht0 ht1
    have h1 := hVconv.2 (Set.mem_univ y) (Set.mem_univ 0) ht0.le (sub_nonneg.2 ht1)
      (by ring : t + (1 - t) = 1)
    rw [smul_zero, add_zero, hV0, smul_zero, add_zero, smul_eq_mul] at h1
    have h2 := hVlow (t • y)
    rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht0.le] at h2
    have h3 : t * (t * ‖A y‖ ^ 2 / 2 - t ^ 2 * ‖y‖ ^ 3 / 6) ≤ t * V y :=
      calc t * (t * ‖A y‖ ^ 2 / 2 - t ^ 2 * ‖y‖ ^ 3 / 6)
          = (t * ‖A y‖) ^ 2 / 2 - (t * ‖y‖) ^ 3 / 6 := by ring
        _ ≤ V (t • y) := h2
        _ ≤ t * V y := h1
    exact le_of_mul_le_mul_left h3 ht0
