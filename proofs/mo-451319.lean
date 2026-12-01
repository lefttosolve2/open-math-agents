import OMAStatements.S_mo_451319
import Mathlib

open OMA.S_mo_451319

theorem OMA.solution : type_of% @OMA.S_mo_451319.main := by
  intro h F H X _ A Z hz
  let i : ↥Zᶜ → X := Subtype.val
  let B := i ⁻¹' A
  let T := i ⁻¹' closure Z
  let j : ↥Tᶜ → ↥Zᶜ := Subtype.val
  let C := j ⁻¹' B
  let k : ↥(closure Z)ᶜ → X := Subtype.val
  let D := k ⁻¹' A
  have hi : Continuous i := continuous_subtype_val
  have hj : Continuous j := continuous_subtype_val
  have hk : Continuous k := continuous_subtype_val
  have ti : T ⊆ interior B := fun _ hx => preimage_interior_subset_interior_preimage hi (hz hx)
  have bi := H _ B T (isClosed_closure.preimage hi) ti
  have bk := H X A (closure Z) isClosed_closure hz
  let e : ↥Tᶜ → ↥(closure Z)ᶜ := fun x => ⟨x.val.val, x.property⟩
  let d : ↥(closure Z)ᶜ → ↥Tᶜ := fun x => ⟨⟨x.val, fun hx => x.property (subset_closure hx)⟩, x.property⟩
  have he : Continuous e := (hi.comp hj).subtype_mk _
  have hd : Continuous d := (hk.subtype_mk _).subtype_mk _
  have mi : Set.MapsTo i B A := fun _ hx => hx
  have mj : Set.MapsTo j C B := fun _ hx => hx
  have mk' : Set.MapsTo k D A := fun _ hx => hx
  have me : Set.MapsTo e C D := fun _ hx => hx
  have md : Set.MapsTo d D C := fun _ hx => hx
  let E := F.map e he me
  let L := F.map d hd md
  have left (a : h _ C) : L (E a) = a :=
    (F.map_comp e d he hd me md a).symm.trans (F.map_id C a)
  have right (a : h _ D) : E (L a) = a :=
    (F.map_comp d e hd he md me a).symm.trans (F.map_id D a)
  have be : Function.Bijective E := ⟨Function.LeftInverse.injective left, Function.RightInverse.surjective right⟩
  change Function.Bijective (F.map j hj mj) at bi
  change Function.Bijective (F.map k hk mk') at bk
  change Function.Bijective (F.map i hi mi)
  apply (Function.Bijective.of_comp_iff _ bi).mp
  have eqn : F.map i hi mi ∘ F.map j hj mj = F.map k hk mk' ∘ E := by
    funext a
    exact (F.map_comp j i hj hi mj mi a).symm.trans (F.map_comp e k he hk me mk' a)
  rw [eqn]
  exact bk.comp be
