import OMAStatements.S_mo_429519
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

private noncomputable def w (n : ℕ) : ℝ := if n % 2 = 0 then 1/4 else 3/4
private lemma wb (n : ℕ) : 1/4 ≤ w n ∧ w n ≤ 3/4 := by unfold w; split <;> norm_num
private noncomputable def mix (n : ℕ) : Measure ℝ := ENNReal.ofReal (w n) • gaussianReal n n + ENNReal.ofReal (1-w n) • gaussianReal 0 n
private lemma posw (n : ℕ) : 0 ≤ w n ∧ 0 ≤ 1-w n := by constructor <;> linarith [(wb n).1,(wb n).2]
private lemma prob (n : ℕ) : IsProbabilityMeasure (mix n) := by
  constructor
  simp [mix, ← ENNReal.ofReal_add (posw n).1 (posw n).2]
private lemma inte (n : ℕ) (t : ℝ) : Integrable (fun x => Real.exp (t*x)) (mix n) := by
  apply Integrable.add_measure <;> apply Integrable.smul_measure (integrable_exp_mul_gaussianReal t) <;> simp
private noncomputable def K (t : ℝ) := t^2/2 + max t 0
private lemma conv : StrictConvexOn ℝ univ K := by
  apply StrictConvexOn.add_convexOn (f := fun t : ℝ => t^2/2) (g := fun t => max t 0)
  · refine ⟨convex_univ, ?_⟩
    intro x hx y hy h a b ha hb hab
    simp only [smul_eq_mul]
    have eq : a*x+b*y = x+b*(y-x) := by linear_combination x*hab
    rw [eq]
    have hh : 0 < a*b*(y-x)^2 := by have hz := sub_ne_zero.mpr h.symm; positivity
    nlinarith only [hh, hab, show a*b*(y-x)^2 + b^2*(y-x)^2 = b*(y-x)^2 by linear_combination b*(y-x)^2*hab, show a*x^2+b*x^2=x^2 by linear_combination x^2*hab]
  · exact (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
private lemma cumul (t : ℝ) : Tendsto (fun n => cgf id (mix n) t / (n : ℝ)) atTop (𝓝 (K t)) := by
  have bound (n : ℕ) : Real.exp ((n:ℝ)*K t) / 4 ≤ mgf id (mix n) t ∧ mgf id (mix n) t ≤ Real.exp ((n:ℝ)*K t) := by
    have form : mgf id (mix n) t = w n * Real.exp ((n:ℝ)*t+n*t^2/2) + (1-w n)*Real.exp (0*t+n*t^2/2) := by
      unfold mgf mix
      rw [integral_add_measure, integral_smul_measure, integral_smul_measure]
      · change _ • mgf id (gaussianReal n n) t + _ • mgf id (gaussianReal 0 n) t = _
        simp [mgf_id_gaussianReal, ENNReal.toReal_ofReal, (posw n).1,(posw n).2]
      all_goals apply Integrable.smul_measure (integrable_exp_mul_gaussianReal t); simp
    rw [form]; unfold K
    rcases le_total t 0 with ht|ht
    · rw [max_eq_right ht]; simp only [add_zero,zero_mul,zero_add]; rw [show (n:ℝ)*(t^2/2)=n*t^2/2 by ring]
      have he : Real.exp ((n:ℝ)*t+n*t^2/2) ≤ Real.exp (n*t^2/2) := Real.exp_le_exp.mpr (by nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) ht])
      constructor <;> nlinarith [mul_nonneg (posw n).1 (Real.exp_pos ((n:ℝ)*t+n*t^2/2)).le, mul_nonneg (sub_nonneg.mpr (wb n).2) (Real.exp_pos ((n:ℝ)*t^2/2)).le, mul_le_mul_of_nonneg_left he (posw n).1]
    · rw [max_eq_left ht, show (n:ℝ)*(t^2/2+t)=n*t+n*t^2/2 by ring]; simp only [zero_mul,zero_add]
      have he : Real.exp ((n:ℝ)*t^2/2) ≤ Real.exp (n*t+n*t^2/2) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (Nat.cast_nonneg n) ht])
      constructor <;> nlinarith [mul_nonneg (posw n).2 (Real.exp_pos ((n:ℝ)*t^2/2)).le, mul_nonneg (sub_nonneg.mpr (wb n).1) (Real.exp_pos ((n:ℝ)*t+n*t^2/2)).le, mul_le_mul_of_nonneg_left he (posw n).2]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ => K t - Real.log 4 / n) (h := fun _ => K t)
  · simpa using (tendsto_const_nhds (x := K t)).sub ((tendsto_const_nhds (x := Real.log 4)).div_atTop tendsto_natCast_atTop_atTop)
  · exact tendsto_const_nhds
  all_goals filter_upwards [eventually_gt_atTop 0] with n hn; have hp : (0:ℝ)<n := by exact_mod_cast hn
  · have hh := Real.log_le_log (by positivity) (bound n).1
    rw [Real.log_div (by positivity) (by norm_num), Real.log_exp] at hh
    unfold cgf; apply (le_div_iff₀ hp).2; field_simp; nlinarith
  · have hh := Real.log_le_log (lt_of_lt_of_le (by positivity) (bound n).1) (bound n).2
    rw [Real.log_exp] at hh; exact (div_le_iff₀ hp).2 (by unfold cgf; linarith)

private lemma mean (n : ℕ) (hn : 0<n) : (∫ x, x ∂mix n)/(n:ℝ) = w n := by
  unfold mix
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure]
  · simp [integral_id_gaussianReal, ENNReal.toReal_ofReal,(posw n).1, (posw n).2, hn.ne']
  all_goals apply Integrable.smul_measure IsGaussian.integrable_id; simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429519.main) := by
  intro h
  obtain ⟨m,hm,-⟩ := (h mix (fun n _ => prob n) (fun n t _ => inte n t) K cumul conv).2
  have hw : Tendsto w atTop (𝓝 m) := hm.congr' (by filter_upwards [eventually_gt_atTop 0] with n hn; exact mean n hn)
  have he : Tendsto (fun n : ℕ => 2*n) atTop atTop := tendsto_atTop_atTop.mpr (fun b => ⟨b,fun n hn => by omega⟩)
  have ho : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := tendsto_atTop_atTop.mpr (fun b => ⟨b,fun n hn => by omega⟩)
  have h1 := hw.comp he
  have h2 := hw.comp ho
  simp [Function.comp_def,w] at h1 h2
  linarith
