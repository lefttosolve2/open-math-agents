import OMAStatements.S_mo_456040
import Mathlib

open CategoryTheory Simplicial Opposite OMA.S_mo_456040

universe u

def h456_eqv (P : Type u) [Preorder P] (n : ℕ) : ComposableArrows P n ≃ (Fin (n + 1) →o P) where
  toFun F := F.toOrderHom
  invFun f := f.monotone.functor
  left_inv F := CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)
  right_inv f := rfl

def h456_iso (P : Type u) [Preorder P] : nerve P ≅ chains P :=
  NatIso.ofComponents (fun Δ => (h456_eqv P Δ.unop.len).toIso) (by
    intro Δ Δ' f
    ext x
    rfl)

def h456_map {S T : SSet.{u}} (ψ : S ⟶ T) : Realization S → Realization T :=
  Quot.lift (fun p => chart T p.1 (ψ.app _ p.2.1) p.2.2) (by
    intro a b h
    cases h with
    | reindex n m f c a =>
      show chart T n (ψ.app _ (S.map f.op c)) a = chart T m (ψ.app _ c) (pushWeights f.toOrderHom a)
      rw [NatTrans.naturality_apply]
      exact Quot.sound (Gluing.reindex n m f (ψ.app _ c) a))

lemma h456_map_chart {S T : SSet.{u}} (ψ : S ⟶ T) (n : ℕ) (c : S.obj (op (SimplexCategory.mk n)))
    (a : Barycentric n) : h456_map ψ (chart S n c a) = chart T n (ψ.app _ c) a := rfl

lemma h456_chart_cont (T : SSet.{u}) (n : ℕ) (c : T.obj (op (SimplexCategory.mk n))) :
    Continuous (chart T n c) := by
  rw [continuous_iff_coinduced_le]
  exact le_iSup_of_le n (le_iSup_of_le c le_rfl)

lemma h456_map_cont {S T : SSet.{u}} (ψ : S ⟶ T) : Continuous (h456_map ψ) := by
  refine continuous_iSup_dom.2 fun n => continuous_iSup_dom.2 fun c => ?_
  rw [continuous_coinduced_dom]
  exact h456_chart_cont T n (ψ.app _ c)

def h456_homeo {S T : SSet.{u}} (φ : S ≅ T) : Realization S ≃ₜ Realization T where
  toFun := h456_map φ.hom
  invFun := h456_map φ.inv
  left_inv x := by
    induction x using Quot.ind with
    | mk p =>
      obtain ⟨n, c, a⟩ := p
      show chart S n (φ.inv.app _ (φ.hom.app _ c)) a = chart S n c a
      rw [Iso.hom_inv_id_app_apply]
  right_inv x := by
    induction x using Quot.ind with
    | mk p =>
      obtain ⟨n, c, a⟩ := p
      show chart T n (φ.hom.app _ (φ.inv.app _ c)) a = chart T n c a
      rw [Iso.inv_hom_id_app_apply]
  continuous_toFun := h456_map_cont φ.hom
  continuous_invFun := h456_map_cont φ.inv

theorem OMA.solution : type_of% @OMA.S_mo_456040.main := by
  refine ⟨fun P _ => ⟨⟨h456_iso P⟩, ⟨h456_homeo (h456_iso P)⟩⟩, fun P _ n c => ?_⟩
  exact PartialOrder.mem_nerve_nonDegenerate_iff_strictMono c
