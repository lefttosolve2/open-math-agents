import OMAReductions.R_mo_356238_R1
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
## Trapezoidal error for a semicircle

On [k, k+1] the graph lies above its own chord and below the extension
of the preceding chord. Integrating these bounds leaves a telescoping
difference of slopes, so only the last couple of heights matter.
-/

section SemicircleQuadrature

open Finset Real intervalIntegral
open MeasureTheory (volume)

private noncomputable def F (R x : ℝ) := √(R^2 - x^2)

private theorem cont (R : ℝ) : Continuous (F R) := by
  unfold F
  fun_prop

private theorem nonneg (R x : ℝ) : 0 ≤ F R x := sqrt_nonneg _

private theorem height_sq {R x : ℝ} (h : |x| ≤ R) : F R x ^ 2 = R^2 - x^2 := by
  unfold F
  apply Real.sq_sqrt
  rw [sub_nonneg, ← sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg x) h 2

private theorem chord {R x y a b : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * F R x + b * F R y ≤ F R (a*x + b*y) := by
  have hz : |a*x + b*y| ≤ R := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    calc
      _ ≤ a * R + b * R := by gcongr
      _ = R := by rw [← add_mul, hab, one_mul]
  have identity :
      (F R (a*x + b*y))^2 - (a * F R x + b * F R y)^2 =
      a*b*((x-y)^2 + (F R x - F R y)^2) := by
    rw [height_sq hz]
    linear_combination -a * (height_sq hx) - b * (height_sq hy) -
      (a * (x^2 + (F R x)^2) + b * (y^2 + (F R y)^2) + R^2) * hab
  have H : 0 ≤ a*b*((x-y)^2 + (F R x - F R y)^2) := by positivity
  nlinarith only [identity, H, nonneg R (a*x + b*y)]

private theorem bounds {R k t : ℝ} (hR : 1 ≤ R) (hk : 0 ≤ k) (hk' : k+1 ≤ R)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    F R k + t * (F R (k+1) - F R k) ≤ F R (k+t) ∧
    F R (k+t) ≤ F R k + t * (F R k - F R (k-1)) := by
  obtain ⟨ht,ht'⟩ := ht
  constructor
  · have h := chord (R := R) (x := k) (y := k+1)
      (abs_le.mpr (by constructor <;> linarith)) (abs_le.mpr (by constructor <;> linarith))
      (a := 1-t) (b := t) (by linarith) ht (by ring)
    rw [show (1-t)*k+t*(k+1) = k+t by ring] at h
    linarith
  · have hp : 0 < 1+t := by positivity
    have h := chord (R := R) (x := k-1) (y := k+t)
      (abs_le.mpr (by constructor <;> linarith)) (abs_le.mpr (by constructor <;> linarith))
      (a := t/(1+t)) (b := 1/(1+t)) (by positivity) (by positivity) (by field_simp; ring)
    rw [show t/(1+t)*(k-1)+1/(1+t)*(k+t) = k by field_simp;ring] at h
    field_simp at h
    linarith


private theorem affine (a b : ℝ) :
    (∫ t in (0:ℝ)..1, a + t*b) = a + b/2 := by
  rw [integral_add (f := fun _ => a) (g := fun t => t*b) (continuous_const.intervalIntegrable _ _)
    ((continuous_id.mul continuous_const).intervalIntegrable _ _),
    integral_const, integral_mul_const, integral_id, smul_eq_mul]
  ring

private theorem cell {R k : ℝ} (hR : 1 ≤ R) (hk : 0 ≤ k) (hk' : k+1 ≤ R) :
    (F R k + F R (k+1))/2 ≤ (∫ x in k..k+1, F R x) ∧
    (∫ x in k..k+1, F R x) ≤ (3*F R k - F R (k-1))/2 := by
  have eq := integral_comp_add_left (a := 0) (b := 1) (F R) k
  rw [add_zero] at eq
  have ic : IntervalIntegrable (fun t => F R (k+t)) volume 0 1 :=
    ((cont R).comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  constructor
  · have h := integral_mono_on (f := fun t => F R k + t * (F R (k+1) - F R k))
      zero_le_one ((by fun_prop : Continuous _).intervalIntegrable _ _) ic
      (fun t ht => (bounds hR hk hk' ht).1)
    rw [affine, eq] at h
    linarith
  · have h := integral_mono_on (g := fun t => F R k + t * (F R k - F R (k-1)))
      zero_le_one ic ((by fun_prop : Continuous _).intervalIntegrable _ _)
      (fun t ht => (bounds hR hk hk' ht).2)
    rw [affine, eq] at h
    linarith

private theorem trapezoid {R : ℝ} (hR : 1 ≤ R) (n : ℕ) (hn : (n:ℝ) ≤ R) :
    let S := ∑ i ∈ range n, F R (i+1)
    let I := ∫ x in (0:ℝ)..(n:ℝ), F R x
    F R 0 + 2*S - F R n ≤ 2*I ∧
    2*I ≤ 2*F R 0 - F R (-1) + 2*S + F R (n-1) - 2*F R n := by
  dsimp only
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn ⊢
    rw [sum_range_succ, ← integral_add_adjacent_intervals
      ((cont R).intervalIntegrable 0 (n:ℝ)) ((cont R).intervalIntegrable _ _),
      show (n:ℝ)+1-1 = n by ring]
    obtain ⟨hl,hu⟩ := ih (by linarith)
    obtain ⟨cl,cu⟩ := cell hR (Nat.cast_nonneg _) hn
    constructor <;> linarith

private theorem tail {R x : ℝ} (hx : 0 ≤ x) (h : x ≤ R) :
    0 ≤ (∫ t in x..R, F R t) ∧ (∫ t in x..R, F R t) ≤ (R-x)*F R x := by
  refine ⟨integral_nonneg h (fun t _ => nonneg _ _), ?_⟩
  rw [← smul_eq_mul, ← integral_const]
  exact integral_mono_on h ((cont R).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) fun t ht =>
      Real.sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ hx ht.1 2) _)


private theorem area {R : ℝ} (hR : 1 ≤ R) :
    2*(∫ x in (0:ℝ)..R, F R x) = π * R^2 / 2 := by
  have hp : 0 < R := by linarith
  have he : (fun x => F R (R*x)) = (fun x => R*√(1-x^2)) := by
    funext x
    rw [F, show R^2 - (R*x)^2 = R^2*(1-x^2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le]
  have full := integral_comp_mul_left (a := -1) (b := 1) (F R) hp.ne'
  rw [he, integral_const_mul, integral_sqrt_one_sub_sq, mul_neg_one, mul_one, smul_eq_mul,
    ← integral_add_adjacent_intervals
      ((cont R).intervalIntegrable (-R) 0) ((cont R).intervalIntegrable _ _)] at full
  have even := integral_comp_neg (a := 0) (b := R) (F R)
  rw [show (fun x => F R (-x)) = F R by funext x; simp [F], neg_zero] at even
  rw [← even] at full
  field_simp at full
  linarith

private theorem endpoint {R x : ℝ} (hR : 1 ≤ R) (hx : 0 ≤ x) (h : x ≤ R)
    (hh : R ≤ x + 2) : F R x ≤ 2 * √R := by
  have hv := height_sq (x := x) (R := R) (by rwa [abs_of_nonneg hx])
  have hs := Real.sq_sqrt (x := R) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right (show R-x ≤ 2 by linarith)
    (show 0 ≤ R+x by linarith), Real.sqrt_nonneg R]


theorem OMA.solution : OMA.R_mo_356238_R1.H2 := by
  intro R hR
  let n := ⌊R⌋₊
  have hr : 0 < R := by linarith
  have hn : (n:ℝ) ≤ R := Nat.floor_le hr.le
  have hm : R < (n:ℝ)+1 := Nat.lt_floor_add_one R
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.le_floor (n := 1) (by simpa using hR : ((1:ℕ):ℝ) ≤ R)
  have hs : 1 ≤ √R := Real.one_le_sqrt.mpr hR
  have hz : F R 0 = R := by simp [F, Real.sqrt_sq hr.le]
  have hx : R - F R (-1) ≤ 1 := by
    have hsq := height_sq (x := -1) (R := R) (by simpa using hR)
    nlinarith [nonneg R (-1)]
  have hlate := endpoint hR (x := n) (by positivity) hn (by linarith)
  have hearly := endpoint hR (x := n-1) (by linarith) (by linarith) (by linarith)
  have ⟨ht0,ht1⟩ := tail (Nat.cast_nonneg n) hn
  have ht2 := mul_le_of_le_one_left (nonneg R n) (show R - (n:ℝ) ≤ 1 by linarith)
  have hi := area hR
  rw [← integral_add_adjacent_intervals ((cont R).intervalIntegrable 0 (n:ℝ))
    ((cont R).intervalIntegrable _ _)] at hi
  obtain ⟨hl,hu⟩ := trapezoid hR n hn
  change |R + 2*(∑ i ∈ range n, F R (i+1)) - π * R^2/2| ≤ 4 * √R
  rw [abs_le]
  constructor <;> linarith

end SemicircleQuadrature
