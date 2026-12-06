import OMAStatements.S_mo_251385

namespace OMA.P_mo_251385

open OMA.S_mo_251385 Order

private lemma meetValue_mono {A B : Type*} [DistribLattice A] [Order.Coframe B]
    (f g : SupHom A B) {a b : A} (hab : a ≤ b) :
    meetValue f g a ≤ meetValue f g b := by
  unfold meetValue
  refine le_iInf fun p => ?_
  let p1' : WithBot A := p.val.1 ⊓ (a : WithBot A)
  let p2' : WithBot A := p.val.2 ⊓ (a : WithBot A)
  have hsup : p1' ⊔ p2' = (a : WithBot A) := by
    dsimp only [p1', p2']
    rw [← inf_sup_right, p.property]
    exact inf_eq_right.mpr (WithBot.coe_le_coe.mpr hab)
  have hle1 : extend f p1' ≤ extend f p.val.1 := OrderHomClass.mono (extend f) inf_le_left
  have hle2 : extend g p2' ≤ extend g p.val.2 := OrderHomClass.mono (extend g) inf_le_left
  exact (iInf_le (fun q : Decomposition a => extend f q.val.1 ⊔ extend g q.val.2) ⟨(p1', p2'), hsup⟩).trans
    (sup_le_sup hle1 hle2)

private lemma meetValue_sup {A B : Type*} [DistribLattice A] [Order.Coframe B]
    (f g : SupHom A B) (a b : A) :
    meetValue f g (a ⊔ b) = meetValue f g a ⊔ meetValue f g b := by
  apply le_antisymm
  · unfold meetValue
    rw [sup_iInf_eq]
    refine le_iInf fun q => ?_
    rw [iInf_sup_eq]
    refine le_iInf fun p => ?_
    have hsup : (p.val.1 ⊔ q.val.1) ⊔ (p.val.2 ⊔ q.val.2) = ((a ⊔ b : A) : WithBot A) := by
      calc (p.val.1 ⊔ q.val.1) ⊔ (p.val.2 ⊔ q.val.2)
          = (p.val.1 ⊔ p.val.2) ⊔ (q.val.1 ⊔ q.val.2) := by ac_rfl
        _ = (a : WithBot A) ⊔ (b : WithBot A) := by rw [p.property, q.property]
        _ = ((a ⊔ b : A) : WithBot A) := (WithBot.coe_sup a b).symm
    calc ⨅ r : Decomposition (a ⊔ b), extend f r.val.1 ⊔ extend g r.val.2
        ≤ extend f (p.val.1 ⊔ q.val.1) ⊔ extend g (p.val.2 ⊔ q.val.2) :=
          iInf_le (fun r : Decomposition (a ⊔ b) => extend f r.val.1 ⊔ extend g r.val.2)
            ⟨(p.val.1 ⊔ q.val.1, p.val.2 ⊔ q.val.2), hsup⟩
      _ = (extend f p.val.1 ⊔ extend f q.val.1) ⊔ (extend g p.val.2 ⊔ extend g q.val.2) := by
          rw [map_sup, map_sup]
      _ = (extend f p.val.1 ⊔ extend g p.val.2) ⊔ (extend f q.val.1 ⊔ extend g q.val.2) := by
          ac_rfl
  · exact sup_le (meetValue_mono f g le_sup_left) (meetValue_mono f g le_sup_right)

theorem solution : type_of% @OMA.S_mo_251385.main := by
  intro A B _ _
  let meet : SupHom A B → SupHom A B → SupHom A B := fun f g =>
    { toFun := meetValue f g
      map_sup' := meetValue_sup f g }
  refine ⟨meet, fun _ _ _ => rfl, ?_, ?_⟩
  · intro f g
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a
      change meetValue f g a ≤ f a
      unfold meetValue
      have hsup : (a : WithBot A) ⊔ (⊥ : WithBot A) = (a : WithBot A) := sup_bot_eq _
      calc ⨅ p : Decomposition a, extend f p.val.1 ⊔ extend g p.val.2
          ≤ extend f (a : WithBot A) ⊔ extend g (⊥ : WithBot A) :=
            iInf_le (fun p : Decomposition a => extend f p.val.1 ⊔ extend g p.val.2)
              ⟨((a : WithBot A), ⊥), hsup⟩
        _ = f a := by simp [extend]
    · intro a
      change meetValue f g a ≤ g a
      unfold meetValue
      have hsup : (⊥ : WithBot A) ⊔ (a : WithBot A) = (a : WithBot A) := bot_sup_eq _
      calc ⨅ p : Decomposition a, extend f p.val.1 ⊔ extend g p.val.2
          ≤ extend f (⊥ : WithBot A) ⊔ extend g (a : WithBot A) :=
            iInf_le (fun p : Decomposition a => extend f p.val.1 ⊔ extend g p.val.2)
              ⟨(⊥, (a : WithBot A)), hsup⟩
        _ = g a := by simp [extend]
    · rintro h ⟨hhf, hhg⟩ a
      change h a ≤ meetValue f g a
      unfold meetValue
      refine le_iInf fun p => ?_
      have hle1 : extend h p.val.1 ≤ extend f p.val.1 := by
        cases hx : p.val.1 with
        | bot => simp [extend]
        | coe x => exact hhf x
      have hle2 : extend h p.val.2 ≤ extend g p.val.2 := by
        cases hy : p.val.2 with
        | bot => simp [extend]
        | coe y => exact hhg y
      calc h a = extend h (a : WithBot A) := rfl
        _ = extend h (p.val.1 ⊔ p.val.2) := by rw [p.property]
        _ = extend h p.val.1 ⊔ extend h p.val.2 := map_sup (extend h) _ _
        _ ≤ extend f p.val.1 ⊔ extend g p.val.2 := sup_le_sup hle1 hle2
  · intro f g h
    ext a
    change h a ⊔ meetValue f g a = meetValue (h ⊔ f) (h ⊔ g) a
    unfold meetValue
    rw [sup_iInf_eq]
    refine iInf_congr fun p => ?_
    have hha : h a = extend h p.val.1 ⊔ extend h p.val.2 := by
      calc h a = extend h (a : WithBot A) := rfl
        _ = extend h (p.val.1 ⊔ p.val.2) := by rw [p.property]
        _ = extend h p.val.1 ⊔ extend h p.val.2 := map_sup (extend h) _ _
    have hex1 : extend (h ⊔ f) p.val.1 = extend h p.val.1 ⊔ extend f p.val.1 := by
      cases p.val.1 <;> simp [extend]
    have hex2 : extend (h ⊔ g) p.val.2 = extend h p.val.2 ⊔ extend g p.val.2 := by
      cases p.val.2 <;> simp [extend]
    rw [hha, hex1, hex2]
    ac_rfl

end OMA.P_mo_251385

theorem OMA.solution : type_of% @OMA.S_mo_251385.main :=
  OMA.P_mo_251385.solution
