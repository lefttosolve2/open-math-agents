import OMAStatements.S_arxiv_2410_16249
import Mathlib

/-!
Elementary algebra. Homogeneity: the square roots scale by `r`. Monotonicity: after clearing the
positive denominators, `a * b < a' * b` and `a * √D' ≤ a' * √D` with `a² D' ≤ a'² D`.
`√(8a²) = 2√2 a` gives `a ⋈ a = a / (1 + √2)`, and `√2 - 1 = 1 / (1 + √2)` gives the stepsizes.
-/

open OMA.S_arxiv_2410_16249

namespace PF6_241016249

theorem sJoin_pos_den (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 < a + b + Real.sqrt (a ^ 2 + 6 * a * b + b ^ 2) := by positivity

theorem fJoin_pos_den (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 < a + 4 * b + Real.sqrt (a ^ 2 + 8 * a * b) := by positivity

theorem sqrt_scale (r x : ℝ) (hr : 0 < r) (hx : 0 ≤ x) :
    Real.sqrt (r ^ 2 * x) = r * Real.sqrt x := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]

theorem sJoin_scale (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    sJoin (r * a) (r * b) = r * sJoin a b := by
  unfold sJoin
  have e : (r * a) ^ 2 + 6 * (r * a) * (r * b) + (r * b) ^ 2 = r ^ 2 * (a ^ 2 + 6 * a * b + b ^ 2) := by
    ring
  rw [e, sqrt_scale r _ hr (by positivity)]
  have := sJoin_pos_den a b ha hb
  field_simp

theorem fJoin_scale (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    fJoin (r * a) (r * b) = r * fJoin a b := by
  unfold fJoin
  have e : (r * a) ^ 2 + 8 * (r * a) * (r * b) = r ^ 2 * (a ^ 2 + 8 * a * b) := by ring
  rw [e, sqrt_scale r _ hr (by positivity)]
  have := fJoin_pos_den a b ha hb
  field_simp

theorem sJoin_comm (a b : ℝ) : sJoin a b = sJoin b a := by
  unfold sJoin
  rw [show b ^ 2 + 6 * b * a + a ^ 2 = a ^ 2 + 6 * a * b + b ^ 2 by ring]
  ring_nf

theorem sJoin_mono (a a' b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a < a') :
    sJoin a b < sJoin a' b := by
  have ha' : 0 < a' := ha.trans h
  unfold sJoin
  have d1 := sJoin_pos_den a b ha hb
  have d2 := sJoin_pos_den a' b ha' hb
  rw [div_lt_div_iff₀ d1 d2]
  set s := Real.sqrt (a ^ 2 + 6 * a * b + b ^ 2) with hs
  set s' := Real.sqrt (a' ^ 2 + 6 * a' * b + b ^ 2) with hs'
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s0' : 0 ≤ s' := Real.sqrt_nonneg _
  have ss : s ^ 2 = a ^ 2 + 6 * a * b + b ^ 2 := Real.sq_sqrt (by positivity)
  have ss' : s' ^ 2 = a' ^ 2 + 6 * a' * b + b ^ 2 := Real.sq_sqrt (by positivity)
  have key : a * s' ≤ a' * s := by
    have h2 : (a * s') ^ 2 ≤ (a' * s) ^ 2 := by
      rw [mul_pow, mul_pow, ss, ss']
      nlinarith [mul_pos ha hb, mul_pos (mul_pos ha hb) (sub_pos.2 h), mul_pos hb hb,
        mul_pos (mul_pos hb hb) (sub_pos.2 h), mul_pos ha ha']
    exact (sq_le_sq₀ (by positivity) (by positivity)).1 h2
  nlinarith [mul_pos hb hb, mul_pos (mul_pos hb hb) (sub_pos.2 h), mul_pos ha hb, key]

theorem fJoin_mono_left (a a' b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a < a') :
    fJoin a b < fJoin a' b := by
  have ha' : 0 < a' := ha.trans h
  unfold fJoin
  have d1 := fJoin_pos_den a b ha hb
  have d2 := fJoin_pos_den a' b ha' hb
  rw [div_lt_div_iff₀ d1 d2]
  set s := Real.sqrt (a ^ 2 + 8 * a * b) with hs
  set s' := Real.sqrt (a' ^ 2 + 8 * a' * b) with hs'
  have ss : s ^ 2 = a ^ 2 + 8 * a * b := Real.sq_sqrt (by positivity)
  have ss' : s' ^ 2 = a' ^ 2 + 8 * a' * b := Real.sq_sqrt (by positivity)
  have key : a * s' ≤ a' * s := by
    have h2 : (a * s') ^ 2 ≤ (a' * s) ^ 2 := by
      rw [mul_pow, mul_pow, ss, ss']
      nlinarith [mul_pos (mul_pos ha hb) (sub_pos.2 h), mul_pos ha ha']
    exact (sq_le_sq₀ (by positivity) (by positivity)).1 h2
  nlinarith [mul_pos (mul_pos hb hb) (sub_pos.2 h), mul_pos hb hb, key]

theorem fJoin_mono_right (a b b' : ℝ) (ha : 0 < a) (hb : 0 < b) (h : b < b') :
    fJoin a b < fJoin a b' := by
  have hb' : 0 < b' := hb.trans h
  unfold fJoin
  have d1 := fJoin_pos_den a b ha hb
  have d2 := fJoin_pos_den a b' ha hb'
  rw [div_lt_div_iff₀ d1 d2]
  set s := Real.sqrt (a ^ 2 + 8 * a * b) with hs
  set s' := Real.sqrt (a ^ 2 + 8 * a * b') with hs'
  have ss : s ^ 2 = a ^ 2 + 8 * a * b := Real.sq_sqrt (by positivity)
  have ss' : s' ^ 2 = a ^ 2 + 8 * a * b' := Real.sq_sqrt (by positivity)
  have key : b * s' ≤ b' * s := by
    have h2 : (b * s') ^ 2 ≤ (b' * s) ^ 2 := by
      rw [mul_pow, mul_pow, ss, ss']
      nlinarith [mul_pos (mul_pos ha ha) (mul_pos (sub_pos.2 h) (add_pos hb hb')),
        mul_pos (mul_pos ha (mul_pos hb hb')) (sub_pos.2 h)]
    exact (sq_le_sq₀ (by positivity) (by positivity)).1 h2
  nlinarith [mul_pos (mul_pos ha ha) (sub_pos.2 h), mul_pos ha (sub_pos.2 h), key]

theorem sqrt8 (a : ℝ) (ha : 0 < a) :
    Real.sqrt (a ^ 2 + 6 * a * a + a ^ 2) = 2 * Real.sqrt 2 * a := by
  rw [show a ^ 2 + 6 * a * a + a ^ 2 = (2 * a) ^ 2 * 2 by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]
  ring

theorem sJoin_self (a : ℝ) (ha : 0 < a) : sJoin a a = a / (1 + Real.sqrt 2) := by
  unfold sJoin
  rw [sqrt8 a ha]
  have : 0 < 1 + Real.sqrt 2 := by positivity
  field_simp
  ring

theorem sMid_self (a : ℝ) (ha : 0 < a) : sMid a a = 1 + (Real.sqrt 2 - 1) / a := by
  unfold sMid
  rw [sqrt8 a ha]
  field_simp
  ring

end PF6_241016249

open PF6_241016249 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_16249.main := by
  refine ⟨fun a b ha hb => ⟨fun r hr => ⟨sJoin_scale a b r ha hb hr, fJoin_scale a b r ha hb hr⟩,
    fun a' h => ⟨sJoin_mono a a' b ha hb h, fJoin_mono_left a a' b ha hb h⟩,
    fun b' h => ⟨?_, fJoin_mono_right a b b' ha hb h⟩, sJoin_comm a b, sJoin_self a ha, ?_, ?_⟩,
    fun k => ?_⟩
  · rw [sJoin_comm a b, sJoin_comm a b']
    exact sJoin_mono b b' a hb ha h
  · unfold sJoin
    have hs : 1 < Real.sqrt (a ^ 2 + 6 * a * 1 + 1 ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; nlinarith
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · unfold fJoin
    have hs : 1 < Real.sqrt (1 ^ 2 + 8 * 1 * a) := by
      rw [Real.lt_sqrt (by norm_num)]; nlinarith
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · set q : ℝ := 1 + Real.sqrt 2 with hq
    have q0 : 0 < q := by positivity
    have hx : 0 < q ^ (-(k : ℤ)) := zpow_pos q0 _
    have h2 : Real.sqrt 2 - 1 = q⁻¹ := by
      rw [hq]
      have h3 : (Real.sqrt 2 - 1) * (1 + Real.sqrt 2) = 1 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      exact eq_inv_of_mul_eq_one_left h3
    refine ⟨?_, ?_⟩
    · rw [sMid_self _ hx, h2, zpow_neg, zpow_sub_one₀ q0.ne', zpow_natCast]
      field_simp
    · rw [sJoin_self _ hx, ← hq, zpow_neg, zpow_neg, zpow_add_one₀ q0.ne', zpow_natCast]
      field_simp
