import OMAStatements.S_arxiv_2311_04347

namespace OMA.P_arxiv_2311_04347
open OMA.S_arxiv_2311_04347 Complex

theorem solution : ∀ (α scale : ℝ) (s : ℂ), 0 < α → 0 < scale → 1 - α < s.re →
    mellin (gammaWeight α scale) s =
      (scale : ℂ) ^ (s - 1) * Complex.Gamma ((α : ℂ) + s - 1) / Complex.Gamma α := by
  intro α scale s hα hscale hre
  have hfun : gammaWeight α scale =
      fun t : ℝ => (((t : ℂ) ^ ((α : ℂ) - 1) • (Real.exp (-(t * scale⁻¹)) : ℂ)) /
        ((scale : ℂ) ^ (α : ℂ) * Complex.Gamma α)) := by
    ext t
    simp [gammaWeight, div_eq_mul_inv]
  rw [hfun, mellin_div_const, mellin_cpow_smul]
  have hcomp := mellin_comp_mul_right (fun x : ℝ => (Real.exp (-x) : ℂ)) (s + ((α : ℂ) - 1))
    (inv_pos.mpr hscale)
  rw [hcomp, ← GammaIntegral_eq_mellin]
  have hre_pos : 0 < (s + ((α : ℂ) - 1)).re := by
    simp only [add_re, sub_re, ofReal_re, one_re]
    linarith
  rw [← Complex.Gamma_eq_integral hre_pos]
  have harg : s + ((α : ℂ) - 1) = (α : ℂ) + s - 1 := by ring
  rw [harg, smul_eq_mul]
  have hinv : ((scale⁻¹ : ℝ) : ℂ) ^ (-((α : ℂ) + s - 1)) = (scale : ℂ) ^ ((α : ℂ) + s - 1) := by
    rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite]
    have harg_zero : Complex.arg (scale : ℂ) = 0 := Complex.arg_ofReal_of_nonneg hscale.le
    rw [if_neg (by rw [harg_zero]; exact ne_of_lt (by linarith [Real.pi_pos])), Complex.cpow_neg, inv_inv]
  rw [hinv]
  have hpow : (scale : ℂ) ^ ((α : ℂ) + s - 1) = (scale : ℂ) ^ (α : ℂ) * (scale : ℂ) ^ (s - 1) := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hscale.ne')]
    congr 1; ring
  have hsc_ne : (scale : ℂ) ^ (α : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨h0, _⟩
    exact hscale.ne' (Complex.ofReal_eq_zero.mp h0)
  rw [hpow]
  field_simp [hsc_ne]

end OMA.P_arxiv_2311_04347

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_04347.main := OMA.P_arxiv_2311_04347.solution
