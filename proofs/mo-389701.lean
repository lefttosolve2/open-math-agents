import OMAStatements.S_mo_389701
import Mathlib

open SimpleGraph

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_389701.main := by
  classical
  intro n hn
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let A := {G : SimpleGraph (Fin n) // G.Connected}
  let B := {G : SimpleGraph (Fin n) // ¬ G.Connected}
  let C := {G : SimpleGraph (Fin n) // G.Connected ∧ Gᶜ.Connected}
  let D := {G : A // ¬ G.valᶜ.Connected}
  let e : D ≃ B :=
    { toFun := fun G => ⟨G.val.valᶜ, G.property⟩
      invFun := fun G => ⟨⟨G.valᶜ, G.val.connected_or_connected_compl.resolve_left G.property⟩,
        by simpa using G.property⟩
      left_inv := fun G => by ext; simp
      right_inv := fun G => by ext; simp }
  let e' : {G : A // G.valᶜ.Connected} ≃ C :=
    { toFun := fun G => ⟨G.val.val, G.val.property, G.property⟩
      invFun := fun G => ⟨⟨G.val, G.property.1⟩, G.property.2⟩
      left_inv := fun G => by cases G; rfl
      right_inv := fun G => by cases G; rfl }
  have h₁ : Fintype.card B = Fintype.card (SimpleGraph (Fin n)) - Fintype.card A :=
    Fintype.card_subtype_compl (fun G : SimpleGraph (Fin n) => G.Connected)
  have hle₁ := Fintype.card_subtype_le (fun G : SimpleGraph (Fin n) => G.Connected)
  have hle₂ := Fintype.card_subtype_le (fun G : A => G.valᶜ.Connected)
  have h₂ : Fintype.card D = Fintype.card A - Fintype.card {G : A // G.valᶜ.Connected} := Fintype.card_subtype_compl (fun G : A => G.valᶜ.Connected)
  have h₃ := Fintype.card_congr e
  have h₄ := Fintype.card_congr e'
  change Fintype.card A ≤ Fintype.card (SimpleGraph (Fin n)) at hle₁
  change Fintype.card {G : A // G.valᶜ.Connected} ≤ Fintype.card A at hle₂
  have ha : Fintype.card (SimpleGraph (Fin n)) = Fintype.card B + Fintype.card A :=
    (Nat.sub_eq_iff_eq_add hle₁).mp h₁.symm
  have hb : Fintype.card A = Fintype.card D + Fintype.card {G : A // G.valᶜ.Connected} :=
    (Nat.sub_eq_iff_eq_add hle₂).mp h₂.symm
  rw [h₄, h₃] at hb
  change Fintype.card C + Fintype.card (SimpleGraph (Fin n)) = 2 * Fintype.card A
  rw [ha]
  omega
