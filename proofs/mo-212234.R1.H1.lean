import OMAReductions.R_mo_212234_R1
import Mathlib

-- Credit: @wqty123

open intervalIntegral MeasureTheory

lemma integral_x_add_const (a b v : ℝ) :
    ∫ x in a..b, x + v = (b^2 - a^2)/2 + v*(b-a) := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_id, intervalIntegral.integral_const]
  simp
  ring

lemma inner_abs (v : ℝ) (hv : |v| ≤ 1/2) :
    ∫ x in (0:ℝ)..1, |x - 1/2 + v| = v^2 + 1/4 := by
  let f : ℝ → ℝ := fun u => |u + v|
  have hrewrite : (fun x : ℝ => |x - 1/2 + v|) = fun x => f (x + -1/2) := by
    funext x
    congr 1
    ring
  rw [hrewrite, intervalIntegral.integral_comp_add_right]
  norm_num
  change ∫ x in -(1/2:ℝ)..(1/2:ℝ), f x = v^2 + 1/4
  have hle1 : -(1/2:ℝ) ≤ -v := by
    have hh := abs_le.mp hv
    linarith
  have hle2 : -v ≤ (1/2:ℝ) := by
    have hh := abs_le.mp hv
    linarith
  have hintA : IntervalIntegrable f volume (-(1/2:ℝ)) (-v) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hintB : IntervalIntegrable f volume (-v) (1/2:ℝ) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hintA hintB]
  have hleft : ∫ x in -(1/2:ℝ)..(-v), f x = ∫ x in -(1/2:ℝ)..(-v), -(x+v) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hle1] at hx
    have hxv : x + v ≤ 0 := by linarith [hx.2]
    simp [f, abs_of_nonpos hxv]
  have hright : ∫ x in (-v)..(1/2:ℝ), f x = ∫ x in (-v)..(1/2:ℝ), x+v := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hle2] at hx
    have hxv : 0 ≤ x + v := by linarith [hx.1]
    simp [f, abs_of_nonneg hxv]
  rw [hleft, hright]
  have hln : ∫ x in -(1/2:ℝ)..(-v), -(x+v) = v^2/2 - v/2 + 1/8 := by
    rw [intervalIntegral.integral_neg, integral_x_add_const]
    ring
  have hrn : ∫ x in (-v)..(1/2:ℝ), x+v = v^2/2 + v/2 + 1/8 := by
    rw [integral_x_add_const]
    ring
  rw [hln, hrn]
  ring

lemma outer_eval (t : ℝ) :
    ∫ y in (0:ℝ)..1, (t*(y-1/2))^2 + 1/4 = 1/4 + t^2/12 := by
  let g : ℝ → ℝ := fun z => (t*z)^2 + 1/4
  have hrewrite : (fun y : ℝ => (t*(y-1/2))^2 + 1/4) = fun y => g (y + -1/2) := by
    funext y
    simp [g]
    ring_nf
  rw [hrewrite, intervalIntegral.integral_comp_add_right]
  norm_num
  change ∫ z in -(1/2:ℝ)..(1/2:ℝ), g z = 1/4 + t^2/12
  have hadd : ∫ z in -(1/2:ℝ)..(1/2:ℝ), g z =
      (∫ z in -(1/2:ℝ)..(1/2:ℝ), (t*z)^2) + ∫ z in -(1/2:ℝ)..(1/2:ℝ), (1/4:ℝ) := by
    dsimp [g]
    exact intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [hadd]
  have hzfun : (fun z : ℝ => (t*z)^2) = fun z => t^2*z^2 := by
    funext z
    ring
  rw [hzfun, intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
  simp
  ring


theorem OMA.solution : OMA.R_mo_212234_R1.H1 := by
  intro t ht
  rw [OMA.S_mo_212234.affineMoment]
  have houter : ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, |x - 1/2 + t*(y-1/2)| =
      ∫ y in (0:ℝ)..1, (t*(y-1/2))^2 + 1/4 := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le zero_le_one] at hy
    apply inner_abs
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hyabs : |y - 1/2| ≤ 1/2 := by
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2]
    calc
      |t*(y-1/2)| = t*|y-1/2| := by rw [abs_mul, abs_of_nonneg ht0]
      _ ≤ 1*(1/2) := mul_le_mul ht1 hyabs (abs_nonneg _) zero_le_one
      _ = 1/2 := by ring
  rw [houter, outer_eval]
