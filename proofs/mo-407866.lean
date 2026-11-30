import OMAStatements.S_mo_407866
import Mathlib

open Set MeasureTheory intervalIntegral

namespace OMA.P407866

open OMA.S_mo_407866

private theorem deriv_periodic {f : ℝ → ℝ} (hf : Function.Periodic f period) :
    Function.Periodic (deriv f) period := by
  intro x
  rw [← deriv_comp_add_const]
  exact congrFun (congrArg deriv (funext hf)) x

private theorem parts {f g : ℝ → ℝ} (hf : sectionOnCircle f) (hg : sectionOnCircle g) :
    pairing f (P g) = -(∫ x in (0 : ℝ)..period, deriv f x * deriv g x) := by
  have hfd := (contDiff_infty_iff_deriv.mp hf.1).2
  have hgd := (contDiff_infty_iff_deriv.mp hg.1).2
  have hgdd := (contDiff_infty_iff_deriv.mp hgd).2
  have he := integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := period)
    (fun x _ => ((contDiff_infty_iff_deriv.mp hf.1).1 x).hasDerivAt)
    (fun x _ => ((contDiff_infty_iff_deriv.mp hgd).1 x).hasDerivAt)
    (hfd.continuous.intervalIntegrable 0 period) (hgdd.continuous.intervalIntegrable 0 period)
  have h₁ : f period = f 0 := by simpa using hf.2 0
  have h₂ : deriv g period = deriv g 0 := by simpa using deriv_periodic hg.2 0
  simpa [pairing, P, h₁, h₂] using he

end OMA.P407866

open OMA.S_mo_407866 OMA.P407866 in
theorem OMA.solution : type_of% @OMA.S_mo_407866.main := by
  constructor
  · intro f g hf hg
    have hcomm (u v : ℝ → ℝ) : pairing u v = pairing v u := by
      unfold pairing
      congr 1
      funext x
      exact mul_comm _ _
    rw [hcomm (P f) g, parts hg hf, parts hf hg]
    congr 1
    apply integral_congr
    intro x _
    exact mul_comm _ _
  · rintro ⟨k, hk, h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max k 1)
    have hn₁ : 1 < (n : ℝ) := (le_max_right k 1).trans_lt hn
    have hn₂ : k < (n : ℝ) ^ 2 := by
      have hkn : k < (n : ℝ) := (le_max_left k 1).trans_lt hn
      nlinarith
    let f (x : ℝ) := Real.cos (n * x)
    have hf : sectionOnCircle f := by
      refine ⟨by unfold f; fun_prop, fun x => ?_⟩
      change Real.cos ((n : ℝ) * (x + period)) = Real.cos ((n : ℝ) * x)
      rw [mul_add, period, Real.cos_add_nat_mul_two_pi]
    have hd : deriv f = fun x => -Real.sin (n * x) * n := by
      funext x
      exact ((hasDerivAt_const_mul (n : ℝ)).cos).deriv
    have hdd (x : ℝ) : P f x = -((n : ℝ) ^ 2) * f x := by
      unfold P
      rw [hd]
      have hderiv : HasDerivAt (fun y : ℝ => -Real.sin (n * y) * n)
          ((-(Real.cos (n * x) * n)) * n) x :=
        (((hasDerivAt_const_mul (n : ℝ)).sin.neg).mul_const (n : ℝ))
      rw [hderiv.deriv]
      unfold f
      ring
    have hpos : 0 < ∫ x in (0 : ℝ)..period, f x ^ 2 := by
      have hπ : (0 : ℝ) < period := by unfold period; positivity
      have hc : Continuous (fun x => f x ^ 2) := by unfold f; fun_prop
      simpa using (integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        hπ continuous_const.continuousOn hc.continuousOn
        (fun x _ => sq_nonneg (f x))
        ⟨0, left_mem_Icc.mpr hπ.le, by simp [f]⟩)
    have hvalue : pairing (fun x => P f x + k * f x) f =
        (k - (n : ℝ) ^ 2) * (∫ x in (0 : ℝ)..period, f x ^ 2) := by
      unfold pairing
      rw [← intervalIntegral.integral_const_mul]
      apply integral_congr
      intro x _
      change (P f x + k * f x) * f x = (k - (n : ℝ) ^ 2) * f x ^ 2
      rw [hdd]
      ring
    have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr hn₂) hpos
    exact (not_le_of_gt (hvalue.symm ▸ hneg)) (h f hf)
