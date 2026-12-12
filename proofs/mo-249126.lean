import OMAStatements.S_mo_249126
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open OMA.S_mo_249126
open scoped NNReal

private lemma product_test (f : ℝ → ℝ) : Weighted f ↔
    ∃ L : ℝ≥0, LipschitzWith L (fun x => x * f x) := by
  constructor
  · rintro ⟨K,hK,b,h⟩
    refine ⟨⟨2*K, by positivity⟩, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    simp only [Real.dist_eq]
    change |x*f x - y*f y| ≤ 2*K * |x-y|
    by_cases hx : x = 0
    · subst x
      by_cases hy : y = 0
      · simp [hy]
      simp only [zero_mul, zero_sub, abs_neg, abs_mul]
      nlinarith [b y hy, abs_nonneg y]
    by_cases hy : y = 0
    · subst y
      simp only [zero_mul, sub_zero, abs_mul]
      nlinarith [b x hx, abs_nonneg x]
    rw [show x * f x - y * f y = x * (f x - f y) + (x-y) * f y by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [h x y hx hy, mul_le_mul_of_nonneg_left (b y hy) (abs_nonneg (x-y))]
  · rintro ⟨L,hl⟩
    have H (x y : ℝ) : |x * f x - y * f y| ≤ (L : ℝ) * |x-y| := by
      simpa only [Real.dist_eq] using hl.dist_le_mul x y
    have b (x : ℝ) (hx : x ≠ 0) : |f x| ≤ (L : ℝ) := by
      have h := H x 0
      rw [zero_mul, sub_zero, sub_zero, abs_mul, mul_comm (L : ℝ)] at h
      exact le_of_mul_le_mul_left h (abs_pos.mpr hx)
    refine ⟨2*L, by positivity, fun x hx => (b x hx).trans (by linarith [L.coe_nonneg]), ?_⟩
    intro x y _ hy
    rw [← abs_mul, show x * (f x - f y) = (x*f x - y*f y) - (x-y)*f y by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    nlinarith [H x y, mul_le_mul_of_nonneg_left (b y hy) (abs_nonneg (x-y))]

theorem OMA.solution : type_of% @OMA.S_mo_249126.main := by
  refine ⟨product_test, ?_⟩
  let f := fun x : ℝ => if x < 0 then (-1 : ℝ) else 1
  have he : (fun x => x * f x) = fun x => |x| := by
    funext x
    by_cases hx : x < 0
    · simp [f, hx, abs_of_neg hx]
    · simp [f, hx, abs_of_nonneg (le_of_not_gt hx)]
  refine ⟨f, (product_test f).mpr ⟨1, ?_⟩, ?_⟩
  · rw [he, lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le x y
  · intro hc
    obtain ⟨δ, hd, he'⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
    have h := he' (show dist (-δ/2) 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith : -δ/2 < 0)]
      linarith)
    norm_num [f, show -δ/2 < 0 by linarith, Real.dist_eq] at h
