-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The second central Mellin derivative in logarithmic coordinates

The second derivative of the completed transform at `s = 1` is a log-square
moment. Substitution `t = exp x` puts that moment in the coordinates used by
the trapezoidal quadrature for 234446.a1. The decay hypotheses are the ones
supplied by the two cusp bounds in the modular setting.
-/

open Complex Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace LeftToSolve.BSD

/-- Two applications of Mellin differentiation give the central log-square moment. -/
theorem deriv_deriv_mellin_one {f : ℝ → ℂ} {a b : ℝ}
    (hf : LocallyIntegrableOn f (Ioi 0))
    (htop : f =O[atTop] (fun t : ℝ ↦ t ^ (-a)))
    (hzero : f =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-b)))
    (hb : b < 1) (ha : 1 < a) :
    deriv (deriv (mellin f)) 1 = ∫ t in Ioi (0 : ℝ), (Real.log t : ℂ) ^ 2 * f t := by
  let g : ℝ → ℂ := fun t ↦ Real.log t • f t
  have hnear : ∀ᶠ s : ℂ in 𝓝 1, s.re ∈ Ioo b a :=
    continuous_re.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by simpa using hb) (by simpa using ha))
  have heq : deriv (mellin f) =ᶠ[𝓝 (1 : ℂ)] mellin g :=
    hnear.mono fun _ hs ↦
      (mellin_hasDerivAt_of_isBigO_rpow hf htop hs.2 hzero hs.1).2.deriv
  have hg : LocallyIntegrableOn g (Ioi 0) :=
    hf.continuousOn_smul isOpen_Ioi.isLocallyClosed
      (Real.continuousOn_log.mono (subset_compl_singleton_iff.mpr self_notMem_Ioi))
  obtain ⟨a', h1a', ha'a⟩ := exists_between ha
  obtain ⟨b', hbb', hb'1⟩ := exists_between hb
  have hgtop := isBigO_rpow_top_log_smul ha'a htop
  have hgzero := isBigO_rpow_zero_log_smul hbb' hzero
  have hgd := (mellin_hasDerivAt_of_isBigO_rpow (s := 1) hg hgtop
    (by simpa using h1a') hgzero (by simpa using hb'1)).2
  rw [heq.deriv_eq, hgd.deriv, mellin]
  simp [g, pow_two, Complex.real_smul, mul_assoc]

/-- Substituting `t = exp x` yields the kernel used on the real quadrature grid. -/
theorem deriv_deriv_mellin_one_eq_integral_exp {f : ℝ → ℂ} {a b : ℝ}
    (hf : LocallyIntegrableOn f (Ioi 0))
    (htop : f =O[atTop] (fun t : ℝ ↦ t ^ (-a)))
    (hzero : f =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-b)))
    (hb : b < 1) (ha : 1 < a) :
    deriv (deriv (mellin f)) 1 =
      ∫ x : ℝ, (x : ℂ) ^ 2 * (Real.exp x : ℂ) * f (Real.exp x) := by
  rw [deriv_deriv_mellin_one hf htop hzero hb ha]
  have himage : Real.exp '' (univ : Set ℝ) = Ioi 0 := by
    rw [image_univ, Real.range_exp]
  rw [← himage, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  simp [Real.log_exp, abs_of_pos (Real.exp_pos _), Complex.real_smul, mul_left_comm, mul_assoc]

/-- At a central zero with sign `+1`, the ordinary second derivative is the normalized
Mellin moment. The hypothesis `completion` only needs to hold near the center. -/
theorem ordinarySecondDerivative_eq_logarithmicMellinMoment {L : ℂ → ℂ} {f : ℝ → ℂ}
    {c a b : ℝ} (hc : 0 < c)
    (hf : LocallyIntegrableOn f (Ioi 0))
    (htop : f =O[atTop] (fun t : ℝ ↦ t ^ (-a)))
    (hzero : f =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-b)))
    (hb : b < 1) (ha : 1 < a)
    (hL : AnalyticAt ℂ L 1) (centralZero : L 1 = 0)
    (completion : mellin f =ᶠ[𝓝 (1 : ℂ)]
      (fun s : ℂ ↦ (c : ℂ) ^ (-s) * Complex.Gamma s * L s))
    (reflection : ∀ s : ℂ, mellin f (2 - s) = mellin f s) :
    iteratedDeriv 2 L 1 =
      (c : ℂ) * ∫ x : ℝ, (x : ℂ) ^ 2 * (Real.exp x : ℂ) * f (Real.exp x) := by
  let C : ℂ → ℂ := fun s ↦ (c : ℂ) ^ (-s) * Complex.Gamma s
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hPow : AnalyticAt ℂ (fun s : ℂ ↦ (c : ℂ) ^ (-s)) 1 :=
    ((differentiable_id.neg).const_cpow (Or.inl hc')).analyticAt _
  have hGamma : AnalyticAt ℂ Complex.Gamma 1 := by
    have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
    refine DifferentiableOn.analyticAt (s := {s : ℂ | 0 < s.re}) ?_ (hopen.mem_nhds (by simp))
    intro s hs
    refine (Complex.differentiableAt_Gamma s fun n hn ↦ ?_).differentiableWithinAt
    have hpos : 0 < s.re := hs
    rw [hn, Complex.neg_re, Complex.natCast_re] at hpos
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hC : AnalyticAt ℂ C 1 := hPow.mul hGamma
  have hC1 : C 1 = (c : ℂ)⁻¹ := by simp [C, Complex.cpow_neg]
  have completion' : mellin f =ᶠ[𝓝 (1 : ℂ)] C * L := completion
  have hfirst := congrArg (fun F : ℂ → ℂ ↦ iteratedDeriv 1 F 1) (funext reflection)
  rw [iteratedDeriv_comp_const_sub] at hfirst
  simp only [pow_one, smul_eq_mul, show (2 - 1 : ℂ) = 1 by norm_num] at hfirst
  have hfirstZero : iteratedDeriv 1 (mellin f) 1 = 0 := by
    linear_combination (-1 / 2 : ℂ) * hfirst
  have hfirstProd := (completion'.iteratedDeriv_eq 1).symm.trans hfirstZero
  have hL1 : iteratedDeriv 1 L 1 = 0 := by
    rw [iteratedDeriv_mul (hC.contDiffAt) (hL.contDiffAt)] at hfirstProd
    simpa [Finset.sum_range_succ, hC1, hc', centralZero] using hfirstProd
  have hsecondProd : iteratedDeriv 2 (C * L) 1 = (c : ℂ)⁻¹ * iteratedDeriv 2 L 1 := by
    rw [iteratedDeriv_mul (hC.contDiffAt) (hL.contDiffAt)]
    simp [Finset.sum_range_succ, hC1, centralZero, hL1]
  have hmoment :
      iteratedDeriv 2 (mellin f) 1 =
        ∫ x : ℝ, (x : ℂ) ^ 2 * (Real.exp x : ℂ) * f (Real.exp x) := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact deriv_deriv_mellin_one_eq_integral_exp hf htop hzero hb ha
  rw [← hmoment, completion'.iteratedDeriv_eq 2, hsecondProd, ← mul_assoc,
    mul_inv_cancel₀ hc', one_mul]

end LeftToSolve.BSD
