import OMAStatements.S_mo_438057
import Mathlib

open OMA.S_mo_438057

theorem OMA.titu438057 (c r s a b : ℝ) (hc : 0 < c) (hr : 0 ≤ r) (hs : 0 ≤ s) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    profile c (a * r + b * s) ≤ a * profile c r + b * profile c s := by
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hP0 : 0 < c + 2 * r := by positivity
  have hQ0 : 0 < c + 2 * s := by positivity
  have hU0 : 0 < c + 2 * (a * r + (1 - a) * s) := by
    nlinarith [mul_nonneg ha hr, mul_nonneg hb hs]
  have hP := hP0.ne'
  have hQ := hQ0.ne'
  have hU := hU0.ne'
  have key : a * (c * r ^ 2 / (2 * (c + 2 * r))) + (1 - a) * (c * s ^ 2 / (2 * (c + 2 * s)))
      - c * (a * r + (1 - a) * s) ^ 2 / (2 * (c + 2 * (a * r + (1 - a) * s)))
      = c * a * (1 - a) * (r * (c + 2 * s) - s * (c + 2 * r)) ^ 2
        / (2 * (c + 2 * r) * (c + 2 * s) * (c + 2 * (a * r + (1 - a) * s))) := by
    field_simp
    ring
  have hnn : 0 ≤ c * a * (1 - a) * (r * (c + 2 * s) - s * (c + 2 * r)) ^ 2
      / (2 * (c + 2 * r) * (c + 2 * s) * (c + 2 * (a * r + (1 - a) * s))) := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (mul_nonneg hc.le ha) hb) (sq_nonneg _)
    · exact (mul_pos (mul_pos (mul_pos two_pos hP0) hQ0) hU0).le
  unfold profile
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_438057.main := by
  intro n A c V hc hA hV0 hVc hVlow
  have hmono : ∀ r s : ℝ, 0 ≤ r → r ≤ s → profile c r ≤ profile c s := by
    intro r s hr hrs
    have hs : 0 ≤ s := hr.trans hrs
    unfold profile
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_nonneg (mul_nonneg hc.le (sub_nonneg.2 hrs))
      (add_nonneg (mul_nonneg hc.le (add_nonneg hs hr)) (mul_nonneg (mul_nonneg two_pos.le hr) hs))
    nlinarith [h]
  constructor
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    show profile c ‖A (a • x + b • y)‖ ≤ a • profile c ‖A x‖ + b • profile c ‖A y‖
    have h1 : ‖A (a • x + b • y)‖ ≤ a * ‖A x‖ + b * ‖A y‖ := by
      rw [map_add, map_smul, map_smul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    refine (hmono _ _ (norm_nonneg _) h1).trans ?_
    simp only [smul_eq_mul]
    exact OMA.titu438057 c _ _ a b hc (norm_nonneg _) (norm_nonneg _) ha hb hab
  · intro y
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖A y‖ := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := by
      rw [hr]
      exact norm_nonneg _
    have ht0' : 0 < 3 * c / (3 * c + 2 * r) := by positivity
    have ht1' : 3 * c / (3 * c + 2 * r) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = 3 * c / (3 * c + 2 * r) := ⟨_, rfl⟩
    have ht0 : 0 < t := by
      rw [htdef]
      exact ht0'
    have ht1 : t ≤ 1 := by
      rw [htdef]
      exact ht1'
    have hconv := hVc.2 (Set.mem_univ y) (Set.mem_univ (0 : EuclideanSpace ℝ (Fin n))) ht0.le
      (sub_nonneg.2 ht1) (by ring)
    rw [smul_zero, add_zero, hV0, smul_zero, add_zero, smul_eq_mul] at hconv
    have hlow := hVlow (t • y)
    rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht0.le, ← hr] at hlow
    have hN := hA y
    rw [← hr] at hN
    have h2 : (t * ‖y‖) ^ 3 ≤ t ^ 3 * (r ^ 3 / c) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hc).2 hN) (by positivity)
    have hlow' : t ^ 2 * r ^ 2 / 2 - (t * ‖y‖) ^ 3 / 6 ≤ V (t • y) := by
      have e : (t * r) ^ 2 = t ^ 2 * r ^ 2 := by ring
      rw [← e]
      exact hlow
    have hden1 : (3 * c + 2 * r) ≠ 0 := by positivity
    have hden2 : (c + 2 * r) ≠ 0 := by positivity
    have key : t ^ 2 * r ^ 2 / 2 - t ^ 3 * (r ^ 3 / c) / 6 - t * profile c r
        = t * (r ^ 2 / 2) * ((9 * r * c + 2 * r ^ 2) * c / ((3 * c + 2 * r) ^ 2 * (c + 2 * r))) := by
      rw [htdef]
      unfold profile
      field_simp
      ring
    have hnn : 0 ≤ t * (r ^ 2 / 2)
        * ((9 * r * c + 2 * r ^ 2) * c / ((3 * c + 2 * r) ^ 2 * (c + 2 * r))) := by positivity
    have h3 : t * profile c r ≤ t * V y := by linarith [key, hnn, h2, hlow', hconv]
    rw [← hr]
    exact le_of_mul_le_mul_left h3 ht0
