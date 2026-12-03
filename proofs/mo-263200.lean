import OMAStatements.S_mo_263200

open OMA.S_mo_263200 Matrix Finset

theorem OMA.solution : type_of% @OMA.S_mo_263200.main := by
  classical
  intro g
  let B := BinaryVector g
  let E := {c : Characteristic g // parity c = 0}
  let O := {c : Characteristic g // parity c = 1}
  let n := Fintype.card B
  have bit : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have dbl : ∀ x : ZMod 2, x+x = 0 := by decide
  have pick (a : B) (ha : a ≠ 0) : ∃ i, a i = 1 := by
    by_contra! h
    apply ha
    funext i
    exact (bit (a i)).resolve_right (h i)
  let δ (a : B) : B :=
    if ha : a=0 then 0 else Pi.single (pick a ha).choose 1
  let σ (c : Characteristic g) : Characteristic g := (c.1,c.2+δ c.1)
  have hσ (c : Characteristic g) (hc : c.1 ≠ 0) : parity (σ c) = parity c+1 := by
    change c.1 ⬝ᵥ (c.2+δ c.1) = c.1 ⬝ᵥ c.2+1
    rw [dotProduct_add,show δ c.1 = Pi.single (pick c.1 hc).choose 1 by simp [δ,hc],
      dotProduct_single_one,(pick c.1 hc).choose_spec]
  have invol (c : Characteristic g) : σ (σ c) = c := by
    apply Prod.ext
    · rfl
    · change c.2+δ c.1+δ c.1=c.2
      rw [add_assoc,show δ c.1+δ c.1=0 from funext fun i => dbl _,add_zero]
  have hov (o : O) : o.1.1 ≠ 0 := by
    intro h
    have he : parity o.1 = 0 := by unfold parity; simp [h]
    exact one_ne_zero (o.2.symm.trans he)
  let EO : O ≃ {e : E // e.1.1 ≠ 0} :=
    { toFun := fun o => ⟨⟨σ o.1,by rw [hσ _ (hov o),o.2]; exact dbl 1⟩,hov o⟩
      invFun := fun e => ⟨σ e.1.1,by rw [hσ _ e.2,e.1.2,zero_add]⟩
      left_inv := fun o => Subtype.ext (invol o.1)
      right_inv := fun e => Subtype.ext (Subtype.ext (invol e.1.1)) }
  let EN : {e : E // e.1.1 = 0} ≃ B :=
    { toFun := fun e => e.1.1.2
      invFun := fun b => ⟨⟨(0,b),by simp [parity]⟩,rfl⟩
      left_inv := fun e => Subtype.ext (Subtype.ext (Prod.ext e.2.symm rfl))
      right_inv := fun b => rfl }
  have hEN : Fintype.card {e : E // e.1.1 = 0} = n := Fintype.card_congr EN
  have hOE : Fintype.card O = Fintype.card E-n := by
    rw [Fintype.card_congr EO,Fintype.card_subtype_compl,hEN]
  have homax : n ≤ Fintype.card E := by
    rw [← hEN]
    exact Fintype.card_subtype_le _
  let OC : O ≃ {c : Characteristic g // parity c ≠ 0} :=
    Equiv.subtypeEquivRight fun c =>
      ⟨fun h => h ▸ one_ne_zero,fun h => (bit _).resolve_left h⟩
  have hort : Fintype.card O = n*n-Fintype.card E := by
    rw [Fintype.card_congr OC,Fintype.card_subtype_compl]
    rw [Fintype.card_prod]
  have hemax : Fintype.card E ≤ n*n := by
    simpa only [n,Characteristic,Fintype.card_prod] using
      (Fintype.card_subtype_le (fun c : Characteristic g => parity c = 0))
  have hn : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨(0 : B)⟩
  have even_card : Fintype.card E = (n+1).choose 2 := by
    rw [Nat.choose_two_right,Nat.add_sub_cancel,add_mul,one_mul]
    omega
  have odd_card : Fintype.card O = n.choose 2 := by
    rw [Nat.choose_two_right,Nat.mul_sub,Nat.mul_one]
    omega
  refine ⟨⟨Fintype.equivOfCardEq ?_⟩,⟨Fintype.equivOfCardEq ?_⟩⟩
  · simpa only [Pairs,Fintype.card_finset_len,Fintype.card_option,n] using even_card
  · simpa only [Pairs,Fintype.card_finset_len,n] using odd_card
