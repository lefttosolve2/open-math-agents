import OMAStatements.S_arxiv_1811_05300
import Mathlib

namespace OMA.P181105300
open OMA.S_arxiv_1811_05300

theorem u_summable (δ t : ℝ) (hδ : 0 < δ) (ht : 0 < t) :
    Summable fun n : ℕ => heatWeight δ t n * frequency n := by
  set c := t * δ * (Real.pi ^ 2 / 4) with hc
  have hc0 : 0 < c := by positivity
  have hs : Summable fun n : ℕ => Real.pi * ((n:ℝ) ^ 1 * Real.exp (-c * n) + (n:ℝ) ^ 0 * Real.exp (-c * n)) :=
    ((Real.summable_pow_mul_exp_neg_nat_mul 1 hc0).add
      (Real.summable_pow_mul_exp_neg_nat_mul 0 hc0)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · unfold heatWeight frequency; positivity
  · unfold heatWeight frequency
    push_cast
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hpi := Real.pi_pos
    have h1 : Real.exp (-(t * δ) * ((2 * (n:ℝ) + 1) * (Real.pi / 2)) ^ 2) ≤ Real.exp (-c * n) := by
      apply Real.exp_le_exp.mpr
      rw [hc]
      have : (n:ℝ) * (Real.pi ^ 2 / 4) ≤ ((2 * (n:ℝ) + 1) * (Real.pi / 2)) ^ 2 := by
        have : (n:ℝ) ≤ (2 * n + 1) ^ 2 := by nlinarith
        nlinarith [sq_nonneg Real.pi]
      nlinarith [mul_pos ht hδ]
    have h2 : 0 ≤ Real.exp (-c * n) := (Real.exp_pos _).le
    have h3 : (2 * (n:ℝ) + 1) * (Real.pi / 2) ≤ Real.pi * (n + 1) := by nlinarith
    simp only [pow_one, pow_zero, one_mul]
    calc Real.exp (-(t * δ) * ((2 * (n:ℝ) + 1) * (Real.pi / 2)) ^ 2) / 2 * ((2 * (n:ℝ) + 1) * (Real.pi / 2))
        ≤ Real.exp (-c * n) * (Real.pi * (n + 1)) := by
          have h4 : 0 ≤ (2 * (n:ℝ) + 1) * (Real.pi / 2) := by positivity
          have h5 : Real.exp (-(t * δ) * ((2 * (n:ℝ) + 1) * (Real.pi / 2)) ^ 2) / 2 ≤ Real.exp (-c * n) := by
            have := Real.exp_pos (-(t * δ) * ((2 * (n:ℝ) + 1) * (Real.pi / 2)) ^ 2); linarith
          exact mul_le_mul h5 h3 h4 h2
      _ = _ := by ring

theorem freq_ge (n : ℕ) : 1 ≤ frequency n := by
  unfold frequency; push_cast
  have := Real.pi_gt_three
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem w_nonneg (δ t : ℝ) (n : ℕ) : 0 ≤ heatWeight δ t n := by
  unfold heatWeight; positivity

theorem deriv_sin (δ t : ℝ) (hδ : 0 < δ) (ht : 0 < t) (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) (x : ℝ) :
    HasDerivAt (fun z => ∑' n, heatWeight δ t n * Real.sin (frequency n * z) * c n)
      (∑' n, heatWeight δ t n * (frequency n * Real.cos (frequency n * x)) * c n) x := by
  refine hasDerivAt_tsum (𝕜 := ℝ) (F := ℝ) (g := fun n z => heatWeight δ t n * Real.sin (frequency n * z) * c n)
    (g' := fun n z => heatWeight δ t n * (frequency n * Real.cos (frequency n * z)) * c n)
    (u_summable δ t hδ ht) (fun n y => ?_) (fun n y => ?_) (y₀ := 0) ?_ x
  · have := ((hasDerivAt_id y).const_mul (frequency n)).sin
    simp only [id, mul_one] at this
    exact ((this.const_mul (heatWeight δ t n)).mul_const (c n)).congr_deriv (by ring_nf)
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (w_nonneg δ t n),
      abs_of_nonneg (by linarith [freq_ge n] : (0:ℝ) ≤ frequency n)]
    have h1 := Real.abs_cos_le_one (frequency n * y)
    have h2 := hc n
    have h3 := w_nonneg δ t n
    have h4 : 0 ≤ frequency n := by linarith [freq_ge n]
    calc heatWeight δ t n * (frequency n * |Real.cos (frequency n * y)|) * |c n|
        ≤ heatWeight δ t n * (frequency n * 1) * 1 := by gcongr
      _ = _ := by ring
  · simp

theorem deriv_cos (δ t : ℝ) (hδ : 0 < δ) (ht : 0 < t) (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) (x : ℝ) :
    HasDerivAt (fun z => ∑' n, heatWeight δ t n * Real.cos (frequency n * z) * c n)
      (∑' n, heatWeight δ t n * (-(frequency n * Real.sin (frequency n * x))) * c n) x := by
  refine hasDerivAt_tsum (𝕜 := ℝ) (F := ℝ) (g := fun n z => heatWeight δ t n * Real.cos (frequency n * z) * c n)
    (g' := fun n z => heatWeight δ t n * (-(frequency n * Real.sin (frequency n * z))) * c n)
    (u_summable δ t hδ ht) (fun n y => ?_) (fun n y => ?_) (y₀ := 0) ?_ x
  · have := ((hasDerivAt_id y).const_mul (frequency n)).cos
    simp only [id, mul_one] at this
    exact ((this.const_mul (heatWeight δ t n)).mul_const (c n)).congr_deriv (by ring_nf)
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_mul, abs_of_nonneg (w_nonneg δ t n),
      abs_of_nonneg (by linarith [freq_ge n] : (0:ℝ) ≤ frequency n)]
    have h1 := Real.abs_sin_le_one (frequency n * y)
    have h2 := hc n
    have h3 := w_nonneg δ t n
    have h4 : 0 ≤ frequency n := by linarith [freq_ge n]
    calc heatWeight δ t n * (frequency n * |Real.sin (frequency n * y)|) * |c n|
        ≤ heatWeight δ t n * (frequency n * 1) * 1 := by gcongr
      _ = _ := by ring
  · refine Summable.of_norm_bounded (u_summable δ t hδ ht) (fun n => ?_)
    rw [Real.norm_eq_abs, mul_zero, Real.cos_zero, mul_one, abs_mul, abs_of_nonneg (w_nonneg δ t n)]
    have h2 := hc n
    have h3 := w_nonneg δ t n
    calc heatWeight δ t n * |c n| ≤ heatWeight δ t n * frequency n := by
          gcongr; linarith [freq_ge n]

end OMA.P181105300

open OMA.S_arxiv_1811_05300 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1811_05300.main := by
  intro δ t x y hδ ht _ _
  have hs : ∀ a : ℝ, ∀ n : ℕ, |Real.sin (frequency n * a)| ≤ 1 := fun a n => Real.abs_sin_le_one _
  have hc : ∀ a : ℝ, ∀ n : ℕ, |Real.cos (frequency n * a)| ≤ 1 := fun a n => Real.abs_cos_le_one _
  have e1 : (fun z => kernel Real.sin δ t z y) =
      fun z => ∑' n, heatWeight δ t n * Real.sin (frequency n * z) * Real.sin (frequency n * y) := rfl
  have e2 : (fun z => kernel Real.cos δ t x z) =
      fun z => ∑' n, heatWeight δ t n * Real.cos (frequency n * z) * Real.cos (frequency n * x) := by
    funext z; unfold kernel; congr 1; funext n; ring
  have e3 : (fun z => kernel Real.cos δ t z y) =
      fun z => ∑' n, heatWeight δ t n * Real.cos (frequency n * z) * Real.cos (frequency n * y) := rfl
  have e4 : (fun z => kernel Real.sin δ t x z) =
      fun z => ∑' n, heatWeight δ t n * Real.sin (frequency n * z) * Real.sin (frequency n * x) := by
    funext z; unfold kernel; congr 1; funext n; ring
  rw [e1, e2, e3, e4,
    (OMA.P181105300.deriv_sin δ t hδ ht _ (hs y) x).deriv,
    (OMA.P181105300.deriv_cos δ t hδ ht _ (hc x) y).deriv,
    (OMA.P181105300.deriv_cos δ t hδ ht _ (hc y) x).deriv,
    (OMA.P181105300.deriv_sin δ t hδ ht _ (hs x) y).deriv]
  constructor
  · rw [← tsum_neg]; congr 1; funext n; ring
  · rw [← tsum_neg]; congr 1; funext n; ring
