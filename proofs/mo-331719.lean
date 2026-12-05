import OMAStatements.S_mo_331719

namespace OMA.P_mo_331719
open OMA.S_mo_331719

theorem solution :
    let F : ℂ × ℂ → ℂ × ℂ := fun z => (z.1, z.2 + z.1 ^ 2)
    let φ : ℂ × ℂ → ℂ × ℂ := fun z => (z.1, z.2 - z.1 ^ 2)
    Differentiable ℂ F ∧ Differentiable ℂ φ ∧
    F 0 = 0 ∧ φ 0 = 0 ∧
    fderiv ℂ F 0 = ContinuousLinearMap.id ℂ (ℂ × ℂ) ∧
    fderiv ℂ φ 0 = ContinuousLinearMap.id ℂ (ℂ × ℂ) ∧
    ∀ z, F (φ z) = z ∧ φ (F z) = z := by
  dsimp only
  have hsq : HasFDerivAt (fun z : ℂ × ℂ => z.1 ^ 2) (0 : ℂ × ℂ →L[ℂ] ℂ) 0 := by
    have h1 : HasFDerivAt (fun z : ℂ × ℂ => z.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) 0 :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
    have h2 : HasFDerivAt (fun z : ℂ × ℂ => z.1 * z.1)
        ((0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ) 0 :=
      h1.mul h1
    have hfun : (fun z : ℂ × ℂ => z.1 ^ 2) = (fun z : ℂ × ℂ => z.1 * z.1) := by ext z; ring
    rw [hfun]
    have h0 : ((0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + (0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ) = 0 := by
      apply ContinuousLinearMap.ext; intro z; simp
    rwa [h0] at h2
  have hF0 : HasFDerivAt (fun z : ℂ × ℂ => (z.1, z.2 + z.1 ^ 2))
      (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0 := by
    have h1 : HasFDerivAt (fun z : ℂ × ℂ => z.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) 0 :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
    have h2 : HasFDerivAt (fun z : ℂ × ℂ => z.2 + z.1 ^ 2)
        (ContinuousLinearMap.snd ℂ ℂ ℂ + 0) 0 :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.add hsq
    have hprod := h1.prodMk h2
    have heq : (ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ + 0) =
        ContinuousLinearMap.id ℂ (ℂ × ℂ) := by ext <;> simp
    rwa [heq] at hprod
  have hφ0 : HasFDerivAt (fun z : ℂ × ℂ => (z.1, z.2 - z.1 ^ 2))
      (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0 := by
    have h1 : HasFDerivAt (fun z : ℂ × ℂ => z.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) 0 :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
    have h2 : HasFDerivAt (fun z : ℂ × ℂ => z.2 - z.1 ^ 2)
        (ContinuousLinearMap.snd ℂ ℂ ℂ - 0) 0 :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.sub hsq
    have hprod := h1.prodMk h2
    have heq : (ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ - 0) =
        ContinuousLinearMap.id ℂ (ℂ × ℂ) := by ext <;> simp
    rwa [heq] at hprod
  refine ⟨by fun_prop, by fun_prop, by simp, by simp, hF0.fderiv, hφ0.fderiv, fun z => ?_⟩
  constructor <;> ext <;> simp

end OMA.P_mo_331719

theorem OMA.solution : type_of% @OMA.S_mo_331719.main := OMA.P_mo_331719.solution
