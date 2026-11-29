import OMAStatements.S_mo_216152
import Mathlib

/-!
# mo-216152: `a ^ (c (s - 1)) Γ(s)` is always the Mellin transform of a probability density

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/216152

Proof. Put `L = a ^ c > 0` and take the exponential density `f x = L⁻¹ * exp (-(L⁻¹ * x))`.
It is measurable, nonnegative, integrable on `(0, ∞)` with integral `1`. Its Mellin transform
is obtained from that of `exp (-x)` (Euler's integral for `Γ`) by the scaling rules
`mellin_comp_mul_left` and `mellin_const_smul`, giving `L⁻¹ * (L⁻¹) ^ (-s) * Γ(s)`, and
`L⁻¹ * (L⁻¹) ^ (-s) = exp ((s - 1) * c * log a) = a ^ (c (s - 1))`.
-/

open MeasureTheory Set

namespace OMA.P216152

/-- The base function `exp (-x)`, complex valued. -/
noncomputable def g : ℝ → ℂ := fun x => ((Real.exp (-x) : ℝ) : ℂ)

lemma g_conv {s : ℂ} (hs : 0 < s.re) : MellinConvergent g s := by
  have h := Complex.GammaIntegral_convergent hs
  unfold MellinConvergent
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp [g, mul_comm]

lemma g_mellin {s : ℂ} (hs : 0 < s.re) : mellin g s = Complex.Gamma s := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
  simp [g, mul_comm]

lemma cast_eq (b : ℝ) :
    (fun x : ℝ => ((b * Real.exp (-(b * x)) : ℝ) : ℂ)) = fun x => (b : ℂ) • g (b * x) := by
  funext x
  simp [g]

lemma const_eq {a : ℝ} (c : ℝ) (ha : 0 < a) (s : ℂ) :
    (((a ^ c)⁻¹ : ℝ) : ℂ) * (((a ^ c)⁻¹ : ℝ) : ℂ) ^ (-s) = (a : ℂ) ^ ((c : ℂ) * (s - 1)) := by
  have hL : 0 < (a ^ c)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos ha c)
  have hlog : Real.log ((a ^ c)⁻¹) = -(c * Real.log a) := by
    rw [Real.log_inv, Real.log_rpow ha]
  have hne : (((a ^ c)⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hane : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hane,
    ← Complex.ofReal_log hL.le, ← Complex.ofReal_log ha.le, hlog]
  have h1 : (((a ^ c)⁻¹ : ℝ) : ℂ) = Complex.exp ((-(c * Real.log a) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, ← hlog, Real.exp_log hL]
  rw [h1, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma density {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => b * Real.exp (-(b * x))) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), b * Real.exp (-(b * x)) = 1 := by
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-b * x)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 hb
  have he : (fun x : ℝ => b * Real.exp (-(b * x))) = fun x => b * Real.exp (-b * x) := by
    funext x; rw [neg_mul]
  rw [he]
  refine ⟨hi.const_mul b, ?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hb) 0]
  field_simp
  simp

end OMA.P216152

theorem OMA.solution : type_of% @OMA.S_mo_216152.main := by
  intro a c ha
  have hb : 0 < (a ^ c)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos ha c)
  refine ⟨fun x => (a ^ c)⁻¹ * Real.exp (-((a ^ c)⁻¹ * x)), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · fun_prop
  · intro x _
    positivity
  · exact (OMA.P216152.density hb).1
  · exact (OMA.P216152.density hb).2
  · intro s hs
    rw [OMA.P216152.cast_eq]
    have hc : MellinConvergent (fun t : ℝ => OMA.P216152.g ((a ^ c)⁻¹ * t)) s :=
      (MellinConvergent.comp_mul_left hb).mpr (OMA.P216152.g_conv hs)
    refine ⟨hc.const_smul _, ?_⟩
    rw [mellin_const_smul, mellin_comp_mul_left _ _ hb, OMA.P216152.g_mellin hs,
      ← OMA.P216152.const_eq c ha s]
    simp only [smul_eq_mul]
    ring
