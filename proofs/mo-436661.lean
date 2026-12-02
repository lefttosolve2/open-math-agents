import OMAStatements.S_mo_436661
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_436661.main := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hpi
  have hZ : riemannZeta 2 ≠ 0 := by
    rw [riemannZeta_two]; exact div_ne_zero (pow_ne_zero 2 hpi) (by norm_num)
  have hc : HasDerivAt (fun s : ℂ => (2 * (Real.pi : ℂ)) ^ (-s))
      ((2 * (Real.pi : ℂ)) ^ (-(2:ℂ)) * Complex.log (2 * Real.pi) * (-1)) 2 :=
    (hasDerivAt_neg (2:ℂ)).const_cpow (Or.inl h2pi)
  have hG : HasDerivAt Complex.Gamma (1 - (Real.eulerMascheroniConstant : ℂ)) 2 := by
    have := Complex.hasDerivAt_Gamma_nat 1
    simp [harmonic] at this
    convert this using 1
    · ring_nf
    all_goals norm_num
  have hcos : HasDerivAt (fun s : ℂ => Complex.cos (Real.pi * s / 2))
      (-Complex.sin (Real.pi * 2 / 2) * (Real.pi / 2)) 2 := by
    have := (((hasDerivAt_id (2:ℂ)).const_mul (Real.pi : ℂ)).div_const 2).ccos
    simpa using this
  have hζ : HasDerivAt riemannZeta (deriv riemannZeta 2) 2 :=
    (differentiableAt_riemannZeta (by norm_num)).hasDerivAt
  have hP := (((hc.const_mul 2).mul hG).mul hcos).mul hζ
  have hev : (fun s : ℂ => riemannZeta (1 - s)) =ᶠ[nhds 2]
      (fun s : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
        Complex.cos (Real.pi * s / 2) * riemannZeta s) := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re)] with s hs
    have hs' : (1:ℝ) < s.re := hs
    refine riemannZeta_one_sub (fun n hn => ?_) (fun hn => ?_)
    · rw [hn] at hs'; simp at hs'; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    · rw [hn] at hs'; simp at hs'
  have hh := (hP.congr_of_eventuallyEq hev)
  have hh2 : HasDerivAt (fun s : ℂ => riemannZeta (1 - s)) (-deriv riemannZeta (-1)) 2 := by
    have := (differentiableAt_riemannZeta (s := (1:ℂ) - 2) (by norm_num)).hasDerivAt.comp_const_sub 1 2
    norm_num at this ⊢
    exact this
  have huniq := hh.unique hh2
  have hm1 : riemannZeta (-1) = 2 * (2 * (Real.pi : ℂ)) ^ (-(2:ℂ)) * Complex.Gamma 2 *
        Complex.cos (Real.pi * 2 / 2) * riemannZeta 2 := by
    have := riemannZeta_one_sub (s := 2) (fun n hn => ?_) (by norm_num)
    · norm_num at this ⊢; exact this
    · have := congrArg Complex.re hn; simp at this; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hcpow : (2 * (Real.pi : ℂ)) ^ (-(2:ℂ)) ≠ 0 := by
    rw [Complex.cpow_neg]; exact inv_ne_zero (by rw [Complex.cpow_ofNat]; exact pow_ne_zero 2 h2pi)
  have hpi1 : Complex.cos (Real.pi * 2 / 2) = -1 := by
    rw [show (Real.pi : ℂ) * 2 / 2 = Real.pi by ring]; exact Complex.cos_pi
  have hpi2 : Complex.sin (Real.pi * 2 / 2) = 0 := by
    rw [show (Real.pi : ℂ) * 2 / 2 = Real.pi by ring]; exact Complex.sin_pi
  have hG2 : Complex.Gamma 2 = 1 := by
    norm_num [Complex.Gamma_nat_eq_factorial]
  simp only [logDeriv_apply, riemannZeta_zero, deriv_riemannZeta_zero]
  have hd : deriv riemannZeta (-1) = -(2 * ((2 * (Real.pi : ℂ)) ^ (-(2:ℂ)) * Complex.log (2 * Real.pi) * (-1)) * Complex.Gamma 2 * Complex.cos (Real.pi * 2 / 2) * riemannZeta 2 + 2 * (2 * (Real.pi : ℂ)) ^ (-(2:ℂ)) * (1 - (Real.eulerMascheroniConstant : ℂ)) * Complex.cos (Real.pi * 2 / 2) * riemannZeta 2 + 2 * (2 * (Real.pi : ℂ)) ^ (-(2:ℂ)) * Complex.Gamma 2 * (-Complex.sin (Real.pi * 2 / 2) * (Real.pi / 2)) * riemannZeta 2 + 2 * (2 * (Real.pi : ℂ)) ^ (-(2:ℂ)) * Complex.Gamma 2 * Complex.cos (Real.pi * 2 / 2) * deriv riemannZeta 2) := by
    have := huniq
    simp only [Pi.mul_apply] at this
    linear_combination this
  rw [hd, hm1, hpi1, hpi2, hG2]
  field_simp
  ring

