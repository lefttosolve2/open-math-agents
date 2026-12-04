import OMAStatements.S_mo_254585
import Mathlib

open Set MeasureTheory Filter
open scoped unitInterval Topology
open OMA.S_mo_254585

private lemma inhabitedH : Nonempty H1Data := ⟨⟨(0,0), by simp⟩⟩

private noncomputable def fac (a b : ℝ) := max (√a / √b) (√b / √a)

private lemma facpos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < fac a b :=
  lt_of_lt_of_le (div_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb)) (le_max_left _ _)

private lemma comparison {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f g : L2) (v : H1Data) :
    residual a f v ≤ fac a b * residual b g v + √a * ‖g-f‖ := by
  let k := fac a b
  let X := √b * ‖v.val.1-g‖
  let Y := (√b)⁻¹ * ‖v.val.2‖
  let R := residual b g v
  let D := √a * ‖g-f‖
  have A := Real.sqrt_pos.2 ha
  have B := Real.sqrt_pos.2 hb
  have K : 0 < k := facpos ha hb
  have h1 : √a ≤ k * √b := (div_le_iff₀ B).1 (le_max_left _ _)
  have h2 : (√a)⁻¹ ≤ k * (√b)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ B, inv_mul_eq_div]; exact le_max_right _ _
  have hX : √a * ‖v.val.1-f‖ ≤ k * X + D := by
    dsimp [X,D]; rw [← mul_assoc]; calc
      _ ≤ √a * (‖v.val.1-g‖ + ‖g-f‖) := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) A.le
      _ ≤ _ := by rw [mul_add]; gcongr
  have hY : (√a)⁻¹ * ‖v.val.2‖ ≤ k * Y := by dsimp [Y]; rw [← mul_assoc]; gcongr
  have R0 : 0 ≤ R := Real.sqrt_nonneg _
  have Rs : R^2 = X^2 + Y^2 := Real.sq_sqrt (by positivity)
  have xr : X ≤ R := by nlinarith [sq_nonneg Y]
  have d0 : 0 ≤ D := by dsimp [D]; positivity
  apply (Real.sqrt_le_iff).2
  refine ⟨by change 0 ≤ k * R + D; positivity, ?_⟩
  calc
    _ ≤ (k*X+D)^2 + (k*Y)^2 := add_le_add (pow_le_pow_left₀ (by positivity) hX 2) (pow_le_pow_left₀ (by positivity) hY 2)
    _ ≤ (k*R+D)^2 := by nlinarith [congrArg (fun z : ℝ => k^2*z) Rs, mul_nonneg (mul_nonneg K.le d0) (sub_nonneg.mpr xr)]

private lemma sidecomp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f g : L2) :
    side a f ≤ fac a b * side b g + √a * ‖g-f‖ := by
  haveI := inhabitedH
  have k := facpos ha hb
  suffices h : (side a f - √a * ‖g-f‖) / fac a b ≤ side b g by linarith [(div_le_iff₀ k).1 h]
  apply le_ciInf
  intro v
  apply (div_le_iff₀ k).2
  have h : side a f ≤ residual a f v := ciInf_le ⟨0, by rintro _ ⟨w,rfl⟩; exact Real.sqrt_nonneg _⟩ v
  linarith [comparison ha hb f g v]

private lemma contside (a : Split → ℝ) (g : Split → L2) (ha : Continuous a) (hg : Continuous g) (hp : ∀ x, 0 < a x) : Continuous (fun x => side (a x) (g x)) := by
  apply continuous_iff_continuousAt.2
  intro x
  have selfK : fac (a x) (a x) = 1 := by simp [fac,(Real.sqrt_pos.2 (hp x)).ne']
  have U : Continuous (fun y => fac (a y) (a x) * side (a x) (g x) + √(a y) * ‖g x-g y‖) := by unfold fac; fun_prop (disch := intro y; positivity [hp y, hp x])
  have L : Continuous (fun y => (side (a x) (g x) - √(a x) * ‖g y-g x‖) / fac (a x) (a y)) := by unfold fac; fun_prop (disch := intro y; positivity [hp y, hp x])
  apply Filter.Tendsto.squeeze (g := fun y => (side (a x) (g x) - √(a x) * ‖g y-g x‖) / fac (a x) (a y)) (h := fun y => fac (a y) (a x) * side (a x) (g x) + √(a y) * ‖g x-g y‖)
  · simpa [selfK] using (L.continuousAt (x := x)).tendsto
  · simpa [selfK] using (U.continuousAt (x := x)).tendsto
  · intro y; apply (div_le_iff₀ (facpos (hp x) (hp y))).2; linarith [sidecomp (hp x) (hp y) (g x) (g y)]
  · intro y; exact sidecomp (hp y) (hp x) _ _

theorem OMA.solution : type_of% @OMA.S_mo_254585.main := by
  intro f _
  apply Continuous.add <;> apply Continuous.pow <;> apply contside
  · exact continuous_subtype_val
  · unfold leftDatum; apply Continuous.comp (ContinuousMap.toLp 2 volume ℝ).continuous; apply ContinuousMap.continuous_of_continuous_uncurry; apply f.continuous.comp; apply Continuous.subtype_mk; fun_prop
  · exact fun x => x.2.1
  · fun_prop
  · unfold rightDatum; apply Continuous.comp (ContinuousMap.toLp 2 volume ℝ).continuous; apply ContinuousMap.continuous_of_continuous_uncurry; apply f.continuous.comp; apply Continuous.subtype_mk; fun_prop
  · exact fun x => sub_pos.mpr x.2.2
