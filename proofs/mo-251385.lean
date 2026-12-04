import OMAStatements.S_mo_251385

open Order OMA.S_mo_251385 in
theorem OMA.solution : type_of% @OMA.S_mo_251385.main := by
  intro A B _ _
  have mono (f g : SupHom A B) : Monotone (meetValue f g) := by
    intro a b hab
    apply le_iInf
    intro p
    have hc : (a : WithBot A) ≤ b := WithBot.coe_le_coe.mpr hab
    let q : Decomposition a := ⟨(a ⊓ p.val.1, (a : WithBot A) ⊓ p.val.2), by
      change _ ⊔ _ = _
      rw [← inf_sup_left,p.property,inf_eq_left.mpr hc]⟩
    exact (iInf_le _ q).trans (sup_le_sup (OrderHomClass.mono (extend f) inf_le_right) (OrderHomClass.mono (extend g) inf_le_right))
  let meet (f g : SupHom A B) : SupHom A B :=
    { toFun := meetValue f g
      map_sup' := by
        intro a b
        apply le_antisymm _ (sup_le ((mono f g) le_sup_left) ((mono f g) le_sup_right))
        unfold meetValue
        rw [iInf_sup_eq]
        refine le_iInf fun p => ?_
        rw [sup_iInf_eq]
        refine le_iInf fun q => ?_
        let t : Decomposition (a ⊔ b) := ⟨(p.val.1 ⊔ q.val.1, p.val.2 ⊔ q.val.2), by
          change _ ⊔ _ = _
          rw [WithBot.coe_sup]
          exact (show (p.val.1 ⊔ q.val.1) ⊔ (p.val.2 ⊔ q.val.2) = (p.val.1 ⊔ p.val.2) ⊔ (q.val.1 ⊔ q.val.2) by ac_rfl).trans (congrArg₂ (· ⊔ ·) p.property q.property)⟩
        apply (iInf_le _ t).trans_eq
        simp only [t, map_sup]
        ac_rfl }
  refine ⟨meet, fun _ _ _ => rfl, ?_, ?_⟩
  · intro f g
    constructor
    · constructor
      · intro a
        let p : Decomposition a := ⟨(a,⊥), sup_bot_eq _⟩
        exact (iInf_le _ p).trans_eq (sup_bot_eq _)
      · intro a
        let p : Decomposition a := ⟨(⊥,a), bot_sup_eq _⟩
        exact (iInf_le _ p).trans_eq (bot_sup_eq _)
    · rintro h ⟨hf,hg⟩ a
      apply le_iInf
      intro p
      have lext {u v : SupHom A B} (huv : u ≤ v) (z : WithBot A) : extend u z ≤ extend v z := by
        induction z using WithBot.recBotCoe with
        | bot => exact le_rfl
        | coe z => exact huv z
      calc
        h a = extend h (p.val.1 ⊔ p.val.2) := by rw [p.property]; rfl
        _ = _ := map_sup _ _ _
        _ ≤ _ := sup_le_sup (lext hf _) (lext hg _)
  · intro f g h
    ext a
    change h a ⊔ (⨅ p : Decomposition a, _) = ⨅ p : Decomposition a, _
    rw [sup_iInf_eq]
    apply iInf_congr
    intro p
    have extSup (u v : SupHom A B) (z : WithBot A) : extend (u ⊔ v) z = extend u z ⊔ extend v z := by
      induction z using WithBot.recBotCoe with
      | bot => exact (bot_sup_eq _).symm
      | coe z => rfl
    have hh : h a = extend h p.val.1 ⊔ extend h p.val.2 := by rw [← map_sup, p.property]; rfl
    rw [hh,extSup,extSup]
    ac_rfl
