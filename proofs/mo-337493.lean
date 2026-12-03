import OMAStatements.S_mo_337493

open OMA.S_mo_337493
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_337493.main := by
  intro U curve o hU hC hregular ho
  let v := tangent curve
  let e₁ : ℝ × ℝ → ℂ := fun q => ‖v q‖⁻¹ • v q
  let e₂ : ℝ × ℝ → ℂ := fun q => o • (Complex.I * e₁ q)
  have hv : ContDiffOn ℝ ∞ v U := (hC.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hn : ContDiffOn ℝ ∞ (fun q => ‖v q‖) U := by
    intro q hq
    exact ((hv.contDiffAt (hU.mem_nhds hq)).norm ℝ (hregular q hq)).contDiffWithinAt
  have he₁ : ContDiffOn ℝ ∞ e₁ U := (hn.inv (fun q hq => norm_ne_zero_iff.mpr (hregular q hq))).smul hv
  have he₂ : ContDiffOn ℝ ∞ e₂ U := by
    unfold e₂
    have hI : ContDiffOn ℝ ∞ (fun _ : ℝ × ℝ => Complex.I) U := contDiffOn_const
    exact (contDiffOn_const (c := o)).smul (hI.mul he₁)
  have h₁ (q : ℝ × ℝ) (hq : q ∈ U) : ‖e₁ q‖ = 1 := by
    have hz : ‖v q‖ ≠ 0 := norm_ne_zero_iff.mpr (hregular q hq)
    simp [e₁,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),hz]
  have h₂ (q : ℝ × ℝ) (hq : q ∈ U) : ‖v q‖ • e₁ q = v q := by
    change ‖v q‖ • (‖v q‖⁻¹ • v q) = _
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hregular q hq)),one_smul]
  refine ⟨e₁,e₂,he₁,he₂,?_,?_⟩
  · intro q hq
    have horth (z : ℂ) : inner ℝ z (Complex.I*z) = 0 := by
      rw [Complex.inner]
      simp [Complex.mul_re, Complex.mul_im]
      <;> ring
    have hnorm : ‖o‖=1 := by rcases ho with rfl|rfl <;> simp
    exact ⟨h₁ q hq,by simp [e₂,norm_smul,norm_mul,hnorm,h₁ q hq],
      by rw [show e₂ q = o • (Complex.I * e₁ q) from rfl,inner_smul_right,horth,mul_zero],h₂ q hq,rfl⟩
  · intro f₁ f₂ hf
    have he (q : ℝ × ℝ) (hq : q ∈ U) : f₁ q = e₁ q := by
      have hh := (hf q hq).2.2.2.1
      have heq : ‖v q‖ • f₁ q = ‖v q‖ • e₁ q := hh.trans (h₂ q hq).symm
      exact (smul_right_injective ℂ (norm_ne_zero_iff.mpr (hregular q hq))) heq
    exact ⟨fun q hq => he q hq,fun q hq => by rw [(hf q hq).2.2.2.2, he q hq]⟩
