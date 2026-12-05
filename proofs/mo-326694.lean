import OMAStatements.S_mo_326694
import Mathlib
open InnerProductSpace Module
universe u v
 theorem OMA.solution : type_of% @OMA.S_mo_326694.main := by
  intro E _ _ _ f u B hB hf
  let R := OMA.S_mo_326694.energyRiesz E
  let C : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + R.symm.toContinuousLinearMap.comp B
  have hder : HasFDerivAt (OMA.S_mo_326694.energyGradient f)
      (R.symm.toContinuousLinearMap.comp (R.toContinuousLinearMap + B)) u := by
    have hh := R.symm.hasFDerivAt.comp u hf
    change HasFDerivAt (fun x => R.symm (fderiv ℝ f x)) _ u at hh
    convert hh using 1
    rfl
  have heq : R.symm.toContinuousLinearMap.comp (R.toContinuousLinearMap + B) = C := by
    ext x; simp [C]
  have hA : HasFDerivAt (OMA.S_mo_326694.energyGradient f) C u := heq ▸ hder
  have hdual : ∀ x y, inner ℝ (R.symm (B x)) y = B x y := by
    intro x y
    change inner ℝ ((toDual ℝ E).symm (B x)) y = B x y
    exact InnerProductSpace.toDual_symm_apply
  have hform : ∀ x y, inner ℝ (C x) y = inner ℝ x y + B x y := by
    intro x y
    simp only [C, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, inner_add_left]
    change inner ℝ x y + inner ℝ (R.symm (B x)) y = _
    rw [hdual]
  have hself : IsSelfAdjoint C := by
    rw [isSelfAdjoint_iff]
    apply ContinuousLinearMap.ext; intro x
    apply ext_inner_right (𝕜 := ℝ); intro y
    change inner ℝ ((ContinuousLinearMap.adjoint C) x) y = inner ℝ (C x) y
    calc
      _ = inner ℝ x (C y) := ContinuousLinearMap.adjoint_inner_left C y x
      _ = inner ℝ (C y) x := real_inner_comm _ _
      _ = inner ℝ y x + B y x := hform y x
      _ = inner ℝ x y + B x y := by rw [real_inner_comm, hB]
      _ = inner ℝ (C x) y := (hform x y).symm
  refine ⟨hA, hself, hform, ?_⟩
  intro F _ _ _ J M hM
  apply ContinuousLinearMap.ext; intro x
  apply ext_inner_right (𝕜 := ℝ); intro y
  rw [hform]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, inner_add_left]
  change inner ℝ x y + B x y = inner ℝ x y + inner ℝ ((ContinuousLinearMap.adjoint J) (M (J x))) y
  rw [ContinuousLinearMap.adjoint_inner_left J y (M (J x))]
  rw [hM]
