import OMAStatements.S_mo_250325

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_250325

def I3 : Type := Fin 3

def I3.p (x : I3) : I3 := show Fin 3 from (show Fin 3 from x) + 1

def I3.z : I3 := show Fin 3 from 0

instance : Category I3 where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

def I3_fan {X Y Z : I3} (f : Z ⟶ X) (g : Z ⟶ Y) : IsLimit (BinaryFan.mk f g) :=
  BinaryFan.isLimitMk (fun _ => PUnit.unit) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl)

instance : HasBinaryProducts I3 :=
  @hasBinaryProducts_of_hasLimit_pair I3 _ (fun {X Y} => ⟨⟨⟨BinaryFan.mk (P := X) PUnit.unit PUnit.unit, I3_fan _ _⟩⟩⟩)

instance : HasTerminal I3 :=
  IsTerminal.hasTerminal (IsTerminal.ofUniqueHom (Y := (show I3 from (0 : Fin 3))) (fun _ => PUnit.unit) (fun _ _ => rfl))

instance : HasFiniteProducts I3 :=
  hasFiniteProducts_of_has_binary_and_terminal

end OMA.S_mo_250325

open OMA.S_mo_250325 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250325.main) := by
  intro h
  obtain ⟨M, _, hM⟩ := h I3 (fun x _ => x.p)
    (fun _ _ => PUnit.unit) (fun _ _ => PUnit.unit)
    (fun X Y => ⟨I3_fan _ _⟩)
  let _ := M
  have h0 := hM I3.z I3.z
  have h1 := hM (I3.z.p) I3.z
  have h2 := hM I3.z (I3.z.p)
  have e := Discrete.eq_of_hom (MonoidalCategory.associator (Discrete.mk I3.z) (Discrete.mk I3.z) (Discrete.mk I3.z)).hom
  rw [h0, h1, h2] at e
  have e3 : (I3.z.p).p = I3.z.p := e
  have : ∀ x : Fin 3, x + 1 + 1 ≠ x + 1 := by decide
  exact this 0 e3
