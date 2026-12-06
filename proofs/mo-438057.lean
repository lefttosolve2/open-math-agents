import OMAStatements.S_mo_438057
import Mathlib

/-!
Proof of MathOverflow 438057 (the stated convex minorant).

Write `g r = c r² / (2 (c + 2r))`, so that `g r = c r / 4 - c² / 8 + c³ / (8 (c + 2r))`.
- *Convexity.* `g` is convex and nondecreasing on `[0, ∞)`. Convexity follows from
  `1/(a u + (1-a) v) ≤ a/u + (1-a)/v`; monotonicity is a direct check. `y ↦ ‖A y‖` is convex and
  nonnegative, so `y ↦ g ‖A y‖` is convex.
- *The minorant.* Put `r = ‖A y‖` and `t = 3c / (3c + 2r) ∈ (0, 1]`. Convexity of `V` and
  `V 0 = 0` give `V (t y) ≤ t V y`. The cubic estimate at `t y` and `c ‖y‖³ ≤ r³` give
  `t V y ≥ t² r² / 2 - t³ r³ / (6c)`, that is `V y ≥ t r² / 2 - t² r³ / (6c)`. The last
  expression minus `g r` equals `c r³ (9c + 2r) / (2 (3c + 2r)² (c + 2r)) ≥ 0`.
-/

open OMA.S_mo_438057

namespace OMA.P438057

lemma profile_eq {c r : ℝ} (h : c + 2 * r ≠ 0) :
    profile c r = c / 4 * r - c ^ 2 / 8 + c ^ 3 / (8 * (c + 2 * r)) := by
  unfold profile
  have h' : c + r * 2 ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

lemma inv_conv {u v a : ℝ} (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    1 / (a * u + (1 - a) * v) ≤ a / u + (1 - a) / v := by
  have hw : 0 < a * u + (1 - a) * v := by
    rcases le_total u v with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 ha1)]
    · nlinarith [mul_le_mul_of_nonneg_left h ha]
  rw [div_add_div _ _ hu.ne' hv.ne', div_le_div_iff₀ hw (mul_pos hu hv)]
  nlinarith [mul_nonneg (mul_nonneg ha (sub_nonneg.2 ha1)) (sq_nonneg (u - v))]

lemma g_conv {c p q a : ℝ} (hc : 0 < c) (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    profile c (a * p + (1 - a) * q) ≤ a * profile c p + (1 - a) * profile c q := by
  have hu : 0 < c + 2 * p := by linarith
  have hv : 0 < c + 2 * q := by linarith
  have hm : 0 ≤ a * p + (1 - a) * q := by nlinarith
  rw [profile_eq (by linarith), profile_eq hu.ne', profile_eq hv.ne']
  have hw : c + 2 * (a * p + (1 - a) * q) = a * (c + 2 * p) + (1 - a) * (c + 2 * q) := by ring
  have key := inv_conv hu hv ha ha1
  rw [← hw] at key
  have hc3 : 0 ≤ c ^ 3 / 8 := by positivity
  have hu' : c + p * 2 ≠ 0 := by linarith
  have hv' : c + q * 2 ≠ 0 := by linarith
  have hw0 : c + 2 * (a * p + (1 - a) * q) ≠ 0 := by linarith
  have hw0' : c + (a * p + (1 - a) * q) * 2 ≠ 0 := by linarith
  have h1 : c ^ 3 / (8 * (c + 2 * (a * p + (1 - a) * q))) =
      c ^ 3 / 8 * (1 / (c + 2 * (a * p + (1 - a) * q))) := by field_simp
  have h2 : a * (c ^ 3 / (8 * (c + 2 * p))) + (1 - a) * (c ^ 3 / (8 * (c + 2 * q))) =
      c ^ 3 / 8 * (a / (c + 2 * p) + (1 - a) / (c + 2 * q)) := by
    field_simp
  have h3 := mul_le_mul_of_nonneg_left key hc3
  nlinarith [h1, h2, h3]

lemma g_mono {c r s : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (hrs : r ≤ s) : profile c r ≤ profile c s := by
  unfold profile
  rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
  nlinarith [mul_nonneg (mul_nonneg hc.le hc.le) (mul_nonneg (sub_nonneg.2 hrs) (by linarith : 0 ≤ s + r)),
    mul_nonneg (mul_nonneg hc.le (mul_nonneg hr (by linarith : (0 : ℝ) ≤ s))) (sub_nonneg.2 hrs)]

end OMA.P438057

open OMA.P438057 in
theorem OMA.solution : type_of% @OMA.S_mo_438057.main := by
  intro n A c V hc hA hV0 hV hlow
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩, fun y => ?_⟩
  · -- convexity
    have hb' : b = 1 - a := by linarith
    subst hb'
    simp only [smul_eq_mul]
    have hw : ‖A (a • x + (1 - a) • y)‖ ≤ a * ‖A x‖ + (1 - a) * ‖A y‖ := by
      rw [map_add, map_smul, map_smul]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    exact (g_mono hc (norm_nonneg _) hw).trans
      (g_conv hc (norm_nonneg _) (norm_nonneg _) ha (by linarith))
  · -- the minorant
    set r := ‖A y‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    set t := 3 * c / (3 * c + 2 * r) with ht
    have hden : 0 < 3 * c + 2 * r := by linarith
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hden]; linarith
    have hconv : V (t • y) ≤ t * V y := by
      have := hV.2 (Set.mem_univ y) (Set.mem_univ 0) ht0.le (by linarith : 0 ≤ 1 - t) (by ring)
      simpa [hV0] using this
    have hl := hlow (t • y)
    rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht0.le] at hl
    have hy3 : t ^ 3 * ‖y‖ ^ 3 / 6 ≤ t ^ 3 * r ^ 3 / (6 * c) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have := mul_le_mul_of_nonneg_left (hA y) (by positivity : (0 : ℝ) ≤ t ^ 3)
      nlinarith
    have hmain : t * (t * r ^ 2 / 2 - t ^ 2 * r ^ 3 / (6 * c)) ≤ t * V y := by
      have e1 : (t * ‖A y‖) ^ 2 / 2 - (t * ‖y‖) ^ 3 / 6 = t ^ 2 * r ^ 2 / 2 - t ^ 3 * ‖y‖ ^ 3 / 6 := by
        rw [hr]; ring
      have e2 : t * (t * r ^ 2 / 2 - t ^ 2 * r ^ 3 / (6 * c)) =
          t ^ 2 * r ^ 2 / 2 - t ^ 3 * r ^ 3 / (6 * c) := by ring
      rw [e2]
      linarith [hl, hconv, e1]
    have hV' : t * r ^ 2 / 2 - t ^ 2 * r ^ 3 / (6 * c) ≤ V y := le_of_mul_le_mul_left hmain ht0
    have hid : t * r ^ 2 / 2 - t ^ 2 * r ^ 3 / (6 * c) - profile c r =
        c * r ^ 3 * (9 * c + 2 * r) / (2 * (3 * c + 2 * r) ^ 2 * (c + 2 * r)) := by
      rw [ht]
      unfold profile
      have h1 : c + 2 * r ≠ 0 := by linarith
      have h1' : c + r * 2 ≠ 0 := by linarith
      have h3 : 3 * c + 2 * r ≠ 0 := by linarith
      have h3' : c * 3 + r * 2 ≠ 0 := by linarith
      have hc0 : c ≠ 0 := hc.ne'
      field_simp
      ring
    have hpos : 0 ≤ c * r ^ 3 * (9 * c + 2 * r) / (2 * (3 * c + 2 * r) ^ 2 * (c + 2 * r)) := by
      positivity
    linarith
