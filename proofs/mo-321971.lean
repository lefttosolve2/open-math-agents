import OMAStatements.S_mo_321971
import Mathlib.Tactic

namespace OMA.P_mo_321971

open CategoryTheory OMA.S_mo_321971

universe w w' v₁ v₂ u₁ u₂

private def punitCat : Category.{w'} PUnit.{w + 1} where
  Hom _ _ := PUnit.{w' + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

lemma main_proof : type_of% @OMA.S_mo_321971.main.{w, w', v₁, v₂, u₁, u₂} := by
  intro C _ D _ F
  constructor
  · intro hpm
    letI : Category.{w'} PUnit.{w + 1} := punitCat.{w, w'}
    obtain ⟨hfaith, hiso⟩ := hpm PUnit.{w + 1}
    constructor
    · refine ⟨fun {a b} {f g} hfg => ?_⟩
      let G : PUnit.{w + 1} ⥤ C := (Functor.const PUnit.{w + 1}).obj a
      let H : PUnit.{w + 1} ⥤ C := (Functor.const PUnit.{w + 1}).obj b
      let α : G ⟶ H := { app := fun _ => f, naturality := fun _ _ _ => by simp [G, H] }
      let β : G ⟶ H := { app := fun _ => g, naturality := fun _ _ _ => by simp [G, H] }
      have hw : Functor.whiskerRight α F = Functor.whiskerRight β F := by
        ext ⟨⟩
        simpa [α, β] using hfg
      have hαβ : α = β := hfaith G H α β hw
      exact congrArg (fun η => η.app PUnit.unit) hαβ
    · intro a b g
      let G : PUnit.{w + 1} ⥤ C := (Functor.const PUnit.{w + 1}).obj a
      let H : PUnit.{w + 1} ⥤ C := (Functor.const PUnit.{w + 1}).obj b
      let e : G ⋙ F ≅ H ⋙ F := NatIso.ofComponents (fun _ => g) (fun _ => by simp [G, H])
      obtain ⟨e', he'⟩ := hiso G H e
      refine ⟨e'.app PUnit.unit, ?_⟩
      ext
      have happ := congrArg (fun η => η.hom.app PUnit.unit) he'
      simpa [e] using happ
  · rintro ⟨hfaith, hiso⟩ X _
    constructor
    · intro G H α β hw
      ext x
      apply hfaith.map_injective
      have happ := congrArg (fun η => η.app x) hw
      simpa using happ
    · intro G H e
      choose e_obj he_obj using fun x : X => hiso (G.obj x) (H.obj x) (e.app x)
      refine ⟨NatIso.ofComponents e_obj ?_, ?_⟩
      · intro x y f
        apply hfaith.map_injective
        rw [F.map_comp, F.map_comp]
        have hx : F.map (e_obj x).hom = e.hom.app x := congrArg Iso.hom (he_obj x)
        have hy : F.map (e_obj y).hom = e.hom.app y := congrArg Iso.hom (he_obj y)
        rw [hx, hy]
        exact e.hom.naturality f
      · ext x
        exact congrArg Iso.hom (he_obj x)

end OMA.P_mo_321971

theorem OMA.solution : type_of% @OMA.S_mo_321971.main :=
  OMA.P_mo_321971.main_proof
