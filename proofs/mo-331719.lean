import OMAStatements.S_mo_331719

/-!
# Explicit nonlinear shear automorphism on `ℂ × ℂ`

We prove `OMA.S_mo_331719.main` for the polynomial shear
`F(z, w) = (z, w + z^2)` and its inverse `φ(z, w) = (z, w - z^2)`.
-/

namespace OMA.P_mo_331719

private def shear (s : ℂ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.1, z.2 + s * z.1 ^ 2)

private lemma shear_differentiable (s : ℂ) : Differentiable ℂ (shear s) := by
  unfold shear
  exact differentiable_fst.prodMk
    (differentiable_snd.add ((differentiable_fst.pow 2).const_mul s))

private lemma shear_fderiv_zero (s : ℂ) :
    fderiv ℂ (shear s) 0 = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
  have hfst : HasFDerivAt (ContinuousLinearMap.fst ℂ ℂ ℂ) (ContinuousLinearMap.fst ℂ ℂ ℂ) 0 :=
    ContinuousLinearMap.hasFDerivAt _
  have hsnd : HasFDerivAt (ContinuousLinearMap.snd ℂ ℂ ℂ) (ContinuousLinearMap.snd ℂ ℂ ℂ) 0 :=
    ContinuousLinearMap.hasFDerivAt _
  have hpair := hfst.prodMk (hsnd.add ((hfst.pow 2).const_smul s))
  refine (hpair.congr_fderiv ?_).fderiv
  exact ContinuousLinearMap.ext fun x => Prod.ext (by simp) (by simp)

end OMA.P_mo_331719

/-- Proof of `OMA.S_mo_331719.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_331719.main := by
  intro F φ
  have hF : F = OMA.P_mo_331719.shear 1 := by
    ext z <;> simp [F, OMA.P_mo_331719.shear]
  have hφ : φ = OMA.P_mo_331719.shear (-1) := by
    ext z
    · simp [φ, OMA.P_mo_331719.shear]
    · simp only [φ, OMA.P_mo_331719.shear]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hF]; exact OMA.P_mo_331719.shear_differentiable 1
  · rw [hφ]; exact OMA.P_mo_331719.shear_differentiable (-1)
  · simp [F]
  · simp [φ]
  · rw [hF]; exact OMA.P_mo_331719.shear_fderiv_zero 1
  · rw [hφ]; exact OMA.P_mo_331719.shear_fderiv_zero (-1)
  · intro z
    constructor <;> ext <;> simp [F, φ]
