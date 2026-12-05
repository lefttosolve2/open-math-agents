import OMAStatements.S_arxiv_2101_04517
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2101.04517`: Switching preserves the complete lift matroid

Define the `ℚ`-linear shear `switchVec potential : (Option V → ℚ) →ₗ[ℚ] (Option V → ℚ)` fixing the
`none` coordinate and shifting each `some v` coordinate by `-potential v * f none`. Its inverse is
`switchVec (-potential)`, so precomposition induces an injective `ℚ`-linear map `switchDual potential`
on the dual space `(Option V → ℚ) →ₗ[ℚ] ℚ`.

Evaluating `switchDual potential` on `liftNormal src dst gain` yields exactly the switched normals
`liftNormal src dst (fun e => -potential (src e) + gain e + potential (dst e))`. Since an injective
linear map preserves `LinearIndepOn`, switching preserves every independent set.
-/

namespace OMA.S_arxiv_2101_04517.ProofAux

open OMA.S_arxiv_2101_04517 (liftCoordinate liftNormal)

private def switchVec {V : Type*} (potential : V → ℚ) :
    (Option V → ℚ) →ₗ[ℚ] (Option V → ℚ) where
  toFun f
    | none => f none
    | some v => f (some v) - potential v * f none
  map_add' f g := by
    funext x
    cases x with
    | none => rfl
    | some v =>
      simp only [Pi.add_apply]
      ring
  map_smul' c f := by
    funext x
    cases x with
    | none => rfl
    | some v =>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring

private lemma switchVec_comp_neg {V : Type*} (potential : V → ℚ) (f : Option V → ℚ) :
    switchVec potential (switchVec (-potential) f) = f := by
  funext x
  cases x with
  | none => rfl
  | some v =>
    simp only [switchVec, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply]
    ring

private def switchDual {V : Type*} (potential : V → ℚ) :
    ((Option V → ℚ) →ₗ[ℚ] ℚ) →ₗ[ℚ] ((Option V → ℚ) →ₗ[ℚ] ℚ) where
  toFun φ := φ.comp (switchVec potential)
  map_add' φ ψ := by
    ext f
    simp only [LinearMap.comp_apply, LinearMap.add_apply]
  map_smul' c φ := by
    ext f
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply]

private lemma switchDual_injective {V : Type*} (potential : V → ℚ) :
    Function.Injective (switchDual potential) := by
  intro φ ψ h
  ext f
  have hf := LinearMap.congr_fun h (switchVec (-potential) f)
  simpa only [switchDual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    switchVec_comp_neg] using hf

private lemma switchDual_liftNormal {V E : Type*}
    (src dst : E → V) (gain : E → ℚ) (potential : V → ℚ) :
    (⇑(switchDual potential)) ∘ liftNormal src dst gain =
      liftNormal src dst (fun e => -potential (src e) + gain e + potential (dst e)) := by
  funext x
  cases x with
  | none =>
    ext f
    rfl
  | some e =>
    ext f
    simp only [Function.comp_apply, switchDual, switchVec, liftNormal, liftCoordinate,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    ring

end OMA.S_arxiv_2101_04517.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_04517.main := by
  intro V E _ _ src dst gain potential S
  rw [← OMA.S_arxiv_2101_04517.ProofAux.switchDual_liftNormal src dst gain potential]
  exact ((OMA.S_arxiv_2101_04517.ProofAux.switchDual potential).linearIndepOn_iff_of_injOn
    (fun _ _ _ _ h => OMA.S_arxiv_2101_04517.ProofAux.switchDual_injective potential h)).symm
