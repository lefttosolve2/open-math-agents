import OMAStatements.S_mo_447365
import Mathlib

namespace OMA.MO447365

open OMA.S_mo_447365
open scoped TensorProduct

variable {G V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

lemma dual_apply' (ρV : Representation ℂ G V) (g : G) (f : Module.Dual ℂ V) (v : V) :
    ρV.dual g f v = f (ρV g⁻¹ v) := by
  rw [Representation.dual_apply]
  rfl

lemma inv_key (ρV : Representation ℂ G V) (ρW : Representation ℂ G W)
    (φ : Representation.IntertwiningMap (ρW.tprod ρV) (Representation.trivial ℂ G ℂ))
    (g : G) (w : W) (v : V) : φ (ρW g w ⊗ₜ ρV g v) = φ (w ⊗ₜ v) := by
  have := Representation.IntertwiningMap.isIntertwining _ _ φ g (w ⊗ₜ v)
  simpa [Representation.tprod_apply] using this

lemma curry_mem (ρV : Representation ℂ G V) (ρW : Representation ℂ G W) (hW : IsSmooth ρW)
    (φ : Representation.IntertwiningMap (ρW.tprod ρV) (Representation.trivial ℂ G ℂ)) (w : W) :
    TensorProduct.curry φ.toLinearMap w ∈ (contragredient ρV).toSubmodule := by
  obtain ⟨H, hH⟩ := hW w
  refine ⟨H, fun h hh => ?_⟩
  ext v
  rw [dual_apply']
  simp only [TensorProduct.curry_apply, Representation.IntertwiningMap.coe_toLinearMap]
  rw [← inv_key ρV ρW φ h w (ρV h⁻¹ v), hH h hh, Representation.self_inv_apply]

noncomputable def fwd (ρV : Representation ℂ G V) (ρW : Representation ℂ G W) (hW : IsSmooth ρW)
    (φ : Representation.IntertwiningMap (ρW.tprod ρV) (Representation.trivial ℂ G ℂ)) :
    Representation.IntertwiningMap ρW (contragredient ρV).toRepresentation :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((TensorProduct.curry φ.toLinearMap).codRestrict _ (curry_mem ρV ρW hW φ)) (by
      intro g w
      apply Subtype.ext
      ext v
      change φ (ρW g w ⊗ₜ v) = ρV.dual g (TensorProduct.curry φ.toLinearMap w) v
      rw [dual_apply']
      simp only [TensorProduct.curry_apply, Representation.IntertwiningMap.coe_toLinearMap]
      rw [← inv_key ρV ρW φ g w (ρV g⁻¹ v), Representation.self_inv_apply])

noncomputable def bwd (ρV : Representation ℂ G V) (ρW : Representation ℂ G W)
    (f : Representation.IntertwiningMap ρW (contragredient ρV).toRepresentation) :
    Representation.IntertwiningMap (ρW.tprod ρV) (Representation.trivial ℂ G ℂ) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (TensorProduct.lift ((contragredient ρV).toSubmodule.subtype ∘ₗ f.toLinearMap)) (by
      intro g x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul w v =>
        simp only [Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul,
          LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
          Representation.IntertwiningMap.coe_toLinearMap, Representation.trivial_apply]
        rw [Representation.IntertwiningMap.isIntertwining _ _ f]
        change ρV.dual g ((f w : Module.Dual ℂ V)) (ρV g v) = _
        rw [dual_apply', Representation.inv_self_apply]
      | add x y hx hy => simp only [map_add, hx, hy])

noncomputable def iso (ρV : Representation ℂ G V) (ρW : Representation ℂ G W) (hW : IsSmooth ρW) :
    Representation.IntertwiningMap (ρW.tprod ρV) (Representation.trivial ℂ G ℂ) ≃ₗ[ℂ]
      Representation.IntertwiningMap ρW (contragredient ρV).toRepresentation where
  toFun := fwd ρV ρW hW
  invFun := bwd ρV ρW
  map_add' φ ψ := by
    ext w v
    rfl
  map_smul' c φ := by
    ext w v
    rfl
  left_inv φ := by
    ext w v
    rfl
  right_inv f := by
    ext w v
    rfl

end OMA.MO447365

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447365.main) := by
  rintro ⟨G, _, _, _, _, _, _, V, W, _, _, _, _, ρV, ρW, _, hW, hE⟩
  exact hE.false (OMA.MO447365.iso ρV ρW hW)
