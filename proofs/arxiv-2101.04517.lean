import OMAStatements.S_arxiv_2101_04517
import Mathlib

open OMA.S_arxiv_2101_04517 in
def OMA.switchEquiv {V : Type*} (potential : V → ℚ) :
    (Option V → ℚ) ≃ₗ[ℚ] (Option V → ℚ) where
  toFun x := fun o => match o with
    | none => x none
    | some v => x (some v) - potential v * x none
  invFun x := fun o => match o with
    | none => x none
    | some v => x (some v) + potential v * x none
  map_add' x y := by
    funext o
    cases o with
    | none => simp
    | some v => simp; ring
  map_smul' c x := by
    funext o
    cases o with
    | none => simp
    | some v => simp; ring
  left_inv x := by
    funext o
    cases o with
    | none => simp
    | some v => simp
  right_inv x := by
    funext o
    cases o with
    | none => simp
    | some v => simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_04517.main := by
  intro V E _ _ src dst gain potential S
  have key : OMA.S_arxiv_2101_04517.liftNormal src dst
      (fun e => -potential (src e) + gain e + potential (dst e)) =
      (OMA.switchEquiv potential).dualMap.toLinearMap ∘
        OMA.S_arxiv_2101_04517.liftNormal src dst gain := by
    funext o
    apply LinearMap.ext
    intro x
    cases o with
    | none =>
      simp [OMA.S_arxiv_2101_04517.liftNormal, OMA.S_arxiv_2101_04517.liftCoordinate,
        OMA.switchEquiv, LinearEquiv.dualMap_apply]
    | some e =>
      simp [OMA.S_arxiv_2101_04517.liftNormal, OMA.S_arxiv_2101_04517.liftCoordinate,
        OMA.switchEquiv, LinearEquiv.dualMap_apply]
      ring
  rw [key]
  exact (LinearMap.linearIndepOn_iff_of_injOn _
    ((OMA.switchEquiv potential).dualMap.injective.injOn)).symm
