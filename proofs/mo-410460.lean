import OMAStatements.S_mo_410460
import Mathlib

/-!
Chain rule and product rule at the zero: the composite `F ∘ e` has derivative `D` at `0`, and
`ξ ↦ P ξ (F (e ξ))` has derivative `P 0 ∘ D + (P' 0 ·) (F (e 0)) = D`, because `P 0` is the identity
and `F (e 0) = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_410460.main := by
  intro E Y _ _ _ _ F D e₁ e₂ P₁ P₂ hF0 hF he₁0 he₂0 he₁ he₂ hP₁ hP₂ hd₁ hd₂
  have key : ∀ (e : E → E) (P : E → Y →L[ℝ] Y), e 0 = 0 →
      HasFDerivAt e (ContinuousLinearMap.id ℝ E) 0 → P 0 = ContinuousLinearMap.id ℝ Y →
      DifferentiableAt ℝ P 0 → HasFDerivAt (fun ξ => P ξ (F (e ξ))) D 0 := by
    intro e P he0 he hP hd
    have hF' : HasFDerivAt F D (e 0) := by
      rw [he0]
      exact hF
    have h1 : HasFDerivAt (fun ξ => F (e ξ)) (D.comp (ContinuousLinearMap.id ℝ E)) 0 :=
      hF'.comp 0 he
    have e2 : (P 0).comp (D.comp (ContinuousLinearMap.id ℝ E)) +
        (fderiv ℝ P 0).flip (F (e 0)) = D := by
      rw [he0, hF0, hP]
      simp
    exact (hd.hasFDerivAt.clm_apply h1).congr_fderiv e2
  exact ⟨key e₁ P₁ he₁0 he₁ hP₁ hd₁, key e₂ P₂ he₂0 he₂ hP₂ hd₂⟩
