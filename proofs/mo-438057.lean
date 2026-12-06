import OMAStatements.S_mo_438057
import Mathlib

namespace OMA.P438057

lemma inv_cvx (c u v a b : ℝ) (hc : 0 < c) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : 1 / (c + 2 * (a * u + b * v)) ≤ a * (1 / (c + 2 * u)) + b * (1 / (c + 2 * v)) := by
  have hX : 0 < c + 2 * u := by linarith
  have hY : 0 < c + 2 * v := by linarith
  have hZ : c + 2 * (a * u + b * v) = a * (c + 2 * u) + b * (c + 2 * v) := by
    have : c = (a + b) * c := by rw [hab, one_mul]
    nlinarith
  rw [hZ]
  set X := c + 2 * u
  set Y := c + 2 * v
  have hZp : 0 < a * X + b * Y := by
    rcases ha.lt_or_eq with ha' | ha'
    · positivity
    · subst ha'; simp at hab; subst hab; simpa using hY
  rw [mul_one_div, mul_one_div, div_add_div _ _ hX.ne' hY.ne', div_le_div_iff₀ hZp (by positivity)]
  have hab2 : X * Y = (a + b) ^ 2 * (X * Y) := by rw [hab]; ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (X - Y))]

lemma prof_eq (c w : ℝ) (hc : 0 < c) (hw : 0 ≤ w) :
    OMA.S_mo_438057.profile c w = c * w / 4 - c ^ 2 / 8 + c ^ 3 / 8 * (1 / (c + 2 * w)) := by
  unfold OMA.S_mo_438057.profile
  have : 0 < c + 2 * w := by linarith
  field_simp
  ring

lemma prof_mono (c r r' : ℝ) (hc : 0 < c) (hr : 0 ≤ r) (hrr : r ≤ r') :
    OMA.S_mo_438057.profile c r ≤ OMA.S_mo_438057.profile c r' := by
  unfold OMA.S_mo_438057.profile
  have h1 : 0 < c + 2 * r := by linarith
  have h2 : 0 < c + 2 * r' := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hr' : 0 ≤ r' := hr.trans hrr
  nlinarith [mul_nonneg hc.le (mul_nonneg (sub_nonneg.2 hrr) (add_nonneg hr hr')),
    mul_nonneg (mul_nonneg hr hr') (sub_nonneg.2 hrr)]

lemma prof_cvx (c u v a b : ℝ) (hc : 0 < c) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : OMA.S_mo_438057.profile c (a * u + b * v) ≤
      a * OMA.S_mo_438057.profile c u + b * OMA.S_mo_438057.profile c v := by
  have hw : 0 ≤ a * u + b * v := by positivity
  rw [prof_eq c _ hc hw, prof_eq c _ hc hu, prof_eq c _ hc hv]
  have h := inv_cvx c u v a b hc hu hv ha hb hab
  have hc3 : 0 ≤ c ^ 3 / 8 := by positivity
  have := mul_le_mul_of_nonneg_left h hc3
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith

lemma prof_le_one (c r : ℝ) (hc : 0 < c) (hr : 0 ≤ r) (h2 : r ≤ 2 * c) :
    OMA.S_mo_438057.profile c r ≤ r ^ 2 / 2 - r ^ 3 / (6 * c) := by
  unfold OMA.S_mo_438057.profile
  have h1 : 0 < c + 2 * r := by linarith
  have key : r ^ 2 / 2 - r ^ 3 / (6 * c) - c * r ^ 2 / (2 * (c + 2 * r))
      = r ^ 3 * (5 * c - 2 * r) / (6 * c * (c + 2 * r)) := by
    field_simp; ring
  have : 0 ≤ r ^ 3 * (5 * c - 2 * r) / (6 * c * (c + 2 * r)) := by
    apply div_nonneg
    · apply mul_nonneg (by positivity); linarith
    · positivity
  linarith

lemma prof_le_two (c r : ℝ) (hc : 0 < c) (hr : 0 ≤ r) :
    OMA.S_mo_438057.profile c r ≤ 3 * c * r / 8 := by
  unfold OMA.S_mo_438057.profile
  have h1 : 0 < c + 2 * r := by linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hc.le (mul_nonneg hr hr), mul_nonneg (mul_nonneg hc.le hc.le) hr]

end OMA.P438057

theorem OMA.solution : type_of% @OMA.S_mo_438057.main := by
  intro n A c V hc hA hV0 hV hlow
  constructor
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    calc OMA.S_mo_438057.profile c ‖A (a • x + b • y)‖
        ≤ OMA.S_mo_438057.profile c (a * ‖A x‖ + b * ‖A y‖) := by
          apply OMA.P438057.prof_mono c _ _ hc (norm_nonneg _)
          rw [map_add, map_smul, map_smul]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ _ := OMA.P438057.prof_cvx c _ _ a b hc (norm_nonneg _) (norm_nonneg _) ha hb hab
  · intro y
    set r := ‖A y‖ with hr
    set s := ‖y‖ with hs
    have hr0 : 0 ≤ r := norm_nonneg _
    have hs0 : 0 ≤ s := norm_nonneg _
    have hcs : c * s ^ 3 ≤ r ^ 3 := hA y
    have hl := hlow y
    rw [← hr, ← hs] at hl
    by_cases h2 : r ≤ 2 * c
    · refine (OMA.P438057.prof_le_one c r hc hr0 h2).trans (le_trans ?_ hl)
      have : s ^ 3 ≤ r ^ 3 / c := by rw [le_div_iff₀ hc]; linarith
      have : r ^ 3 / (6 * c) = r ^ 3 / c / 6 := by ring
      linarith
    · push Not at h2
      have hrpos : 0 < r := by linarith
      set t := 3 * c / (2 * r) with ht
      have htr : t * r = 3 * c / 2 := by rw [ht]; field_simp
      have ht0 : 0 < t := by positivity
      have ht1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; linarith
      have hconv := hV.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin n))) (Set.mem_univ y)
        (sub_nonneg.2 ht1) ht0.le (by ring)
      simp only [smul_zero, zero_add, hV0, smul_eq_mul, mul_zero] at hconv
      have hl2 := hlow (t • y)
      rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht0.le, ← hr, ← hs] at hl2
      have h3 : t * V y ≥ (t * r) ^ 2 / 2 - t ^ 3 * s ^ 3 / 6 := by nlinarith
      have h4 : t ^ 3 * s ^ 3 * c ≤ (t * r) ^ 3 := by
        have := mul_le_mul_of_nonneg_left hcs (by positivity : (0:ℝ) ≤ t ^ 3)
        nlinarith
      rw [htr] at h3 h4
      have h5 : t ^ 3 * s ^ 3 ≤ 27 * c ^ 2 / 8 := by
        have : t ^ 3 * s ^ 3 * c ≤ 27 * c ^ 2 / 8 * c := by nlinarith
        exact le_of_mul_le_mul_right this hc
      have h6 : t * V y ≥ 9 * c ^ 2 / 16 := by nlinarith
      have h7 : 3 * c / 2 * V y ≥ 9 * c ^ 2 / 16 * r := by
        have := mul_le_mul_of_nonneg_right h6 hr0
        nlinarith
      have h8 : V y ≥ 3 * c * r / 8 := by nlinarith
      exact (OMA.P438057.prof_le_two c r hc hr0).trans h8
