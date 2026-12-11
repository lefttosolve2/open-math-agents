import OMAStatements.S_mo_250607
import Mathlib.Tactic

namespace OMA.P_mo_250607

open CategoryTheory CategoryTheory.Limits Opposite

lemma main_proof : type_of% @OMA.S_mo_250607.main := by
  intro P C B _ _ _ _ _ F G _ _ X Y f minimal _ J _ i p hip
  let π : G.obj (op X) ⟶ cokernel (G.map f.op) := cokernel.π (G.map f.op)
  let s : J ⟶ G.obj (op X) := Projective.factorThru i π
  have hsπ : s ≫ π = i := Projective.factorThru_comp i π
  let e : G.obj (op X) ⟶ G.obj (op X) := π ≫ p ≫ s
  have hfe : G.map f.op ≫ e = 0 := by
    change G.map f.op ≫ (π ≫ p ≫ s) = 0
    rw [← Category.assoc, cokernel.condition, zero_comp]
  let h : X ⟶ X := (G.preimage (𝟙 (G.obj (op X)) - e)).unop
  have hGh : G.map h.op = 𝟙 (G.obj (op X)) - e := by
    change G.map (G.preimage (𝟙 (G.obj (op X)) - e)) = 𝟙 (G.obj (op X)) - e
    exact G.map_preimage _
  have hhf : h ≫ f = f := by
    apply Quiver.Hom.op_inj
    apply G.map_injective
    rw [op_comp, G.map_comp, hGh, Preadditive.comp_sub, Category.comp_id, hfe, sub_zero]
  have hFh : IsIso (F.map h) := minimal (F.map h) (by rw [← F.map_comp, hhf])
  have hh_iso : IsIso h := isIso_of_reflects_iso h F
  have hhop_iso : IsIso h.op := inferInstance
  have hsub_iso : IsIso (𝟙 (G.obj (op X)) - e) := by
    rw [← hGh]
    infer_instance
  have hse : s ≫ e = s := by
    change s ≫ (π ≫ p ≫ s) = s
    rw [← Category.assoc, hsπ, ← Category.assoc, hip, Category.id_comp]
  have hs0 : s ≫ (𝟙 (G.obj (op X)) - e) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, hse, sub_self]
  have hs_zero : s = 0 := by
    have := congrArg (· ≫ inv (𝟙 (G.obj (op X)) - e)) hs0
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id, zero_comp] at this
    exact this
  have hi0 : i = 0 := by
    rw [← hsπ, hs_zero, zero_comp]
  rw [← hip, hi0, zero_comp]

end OMA.P_mo_250607

theorem OMA.solution : type_of% @OMA.S_mo_250607.main :=
  OMA.P_mo_250607.main_proof
