import OMAStatements.S_arxiv_2101_04517
import Mathlib

namespace OMA.S_arxiv_2101_04517

private def switchEquiv {V : Type*} (potential : V → ℚ) :
    (Option V → ℚ) ≃ₗ[ℚ] (Option V → ℚ) where
  toFun x := fun
    | none => x none
    | some v => x (some v) - potential v * x none
  map_add' x y := by
    ext o; cases o <;> simp; ring
  map_smul' c x := by
    ext o; cases o <;> simp; ring
  invFun x := fun
    | none => x none
    | some v => x (some v) + potential v * x none
  left_inv x := by
    ext o; cases o <;> simp
  right_inv x := by
    ext o; cases o <;> simp

private def dualSwitchEquiv {V : Type*} (potential : V → ℚ) :
    ((Option V → ℚ) →ₗ[ℚ] ℚ) ≃ₗ[ℚ] ((Option V → ℚ) →ₗ[ℚ] ℚ) where
  toFun L := L.comp (switchEquiv potential).toLinearMap
  map_add' L1 L2 := by ext x; simp
  map_smul' c L := by ext x; simp
  invFun L := L.comp (switchEquiv potential).symm.toLinearMap
  left_inv L := by ext x; simp
  right_inv L := by ext x; simp

private theorem main_proof : ∀ {V E : Type*} [Finite V] [Finite E]
    (src dst : E → V) (gain : E → ℚ) (potential : V → ℚ) (S : Set (Option E)),
    LinearIndepOn ℚ (liftNormal src dst gain) S ↔
      LinearIndepOn ℚ
        (liftNormal src dst (fun e => -potential (src e) + gain e + potential (dst e))) S := by
  intro V E _ _ src dst gain potential S
  have hcomp : liftNormal src dst (fun e => -potential (src e) + gain e + potential (dst e)) =
      (dualSwitchEquiv potential) ∘ liftNormal src dst gain := by
    ext o x
    cases o with
    | none =>
      simp [liftNormal, liftCoordinate, dualSwitchEquiv, switchEquiv]
    | some e =>
      simp [liftNormal, liftCoordinate, dualSwitchEquiv, switchEquiv]
      ring
  rw [hcomp]
  constructor
  · intro h
    exact LinearIndependent.map' h (dualSwitchEquiv potential).toLinearMap (dualSwitchEquiv potential).ker
  · intro h
    have h' := LinearIndependent.map' h (dualSwitchEquiv potential).symm.toLinearMap
      (dualSwitchEquiv potential).symm.ker
    have hfun : (fun x : S => liftNormal src dst gain x) =
        (⇑(dualSwitchEquiv potential).symm.toLinearMap) ∘
          (fun x : S => ((dualSwitchEquiv potential) ∘ liftNormal src dst gain) x) := by
      ext x v
      simp
    rw [LinearIndepOn, hfun]
    exact h'

end OMA.S_arxiv_2101_04517

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_04517.main := OMA.S_arxiv_2101_04517.main_proof
