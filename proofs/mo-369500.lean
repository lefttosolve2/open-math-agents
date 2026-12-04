import OMAStatements.S_mo_369500

open scoped BigOperators
open OMA.S_mo_369500

private noncomputable def transport {G H : Type} [Group G] [Group H] (p : ℕ)
    (e : G ≃* H) : Elementary p G ≃ Elementary p H := by
  let f : Subgroup G ≃ Subgroup H :=
    { toFun := fun A => A.map e.toMonoidHom
      invFun := fun B => B.comap e.toMonoidHom
      left_inv := Subgroup.comap_map_eq_self_of_injective e.injective
      right_inv := Subgroup.map_comap_eq_self_of_surjective e.surjective }
  apply f.subtypeEquiv
  intro A
  change Nonempty (A ≃* _) ↔ Nonempty ((A.map e.toMonoidHom) ≃* _)
  exact ⟨fun ⟨h⟩ => ⟨(e.subgroupMap A).symm.trans h⟩, fun ⟨h⟩ => ⟨(e.subgroupMap A).trans h⟩⟩

private noncomputable def inSubgroup {G : Type} [Group G] (p : ℕ)
    (Q : Subgroup G) : Elementary p Q ≃ {A : Elementary p G // A.1 ≤ Q} := by
  let e : Subgroup Q ≃ {A : Subgroup G // A ≤ Q} := (Subgroup.MapSubtype.orderIso Q).toEquiv
  let f : Elementary p Q ≃ {A : {A : Subgroup G // A ≤ Q} //
      Nonempty (A.1 ≃* Multiplicative (ZMod p × ZMod p))} := by
    apply e.subtypeEquiv
    intro A
    change Nonempty (A ≃* _) ↔ Nonempty ((A.map Q.subtype) ≃* _)
    let m := A.equivMapOfInjective Q.subtype Q.subtype_injective
    exact ⟨fun ⟨h⟩ => ⟨m.symm.trans h⟩, fun ⟨h⟩ => ⟨m.trans h⟩⟩
  exact f.trans
    { toFun := fun ⟨⟨A, ha⟩, he⟩ => ⟨⟨A, he⟩, ha⟩
      invFun := fun ⟨⟨A, he⟩, ha⟩ => ⟨⟨A, ha⟩, he⟩
      left_inv := by rintro ⟨⟨A, ha⟩, he⟩; rfl
      right_inv := by rintro ⟨⟨A, he⟩, ha⟩; rfl }

theorem OMA.solution : type_of% @OMA.S_mo_369500.main := by
  classical
  intro p _ G _ _ P
  letI : Fintype (Sylow p G) := Fintype.ofFinite _
  letI : Fintype (Elementary p G) := Fintype.ofFinite _
  let e : (Σ Q : Sylow p G, {A : Elementary p G // A.1 ≤ (Q : Subgroup G)}) ≃
      (Σ A : Elementary p G, {Q : Sylow p G // A.1 ≤ (Q : Subgroup G)}) :=
    { toFun := fun ⟨Q, ⟨A, h⟩⟩ => ⟨A, ⟨Q, h⟩⟩
      invFun := fun ⟨A, ⟨Q, h⟩⟩ => ⟨Q, ⟨A, h⟩⟩
      left_inv := by rintro ⟨Q, A, h⟩; rfl
      right_inv := by rintro ⟨A, Q, h⟩; rfl }
  have hcard := Nat.card_congr e
  rw [Nat.card_sigma, Nat.card_sigma] at hcard
  rw [← hcard]
  have hc (Q : Sylow p G) :
      Nat.card {A : Elementary p G // A.1 ≤ (Q : Subgroup G)} = Nat.card (Elementary p P) :=
    Nat.card_congr ((inSubgroup p (Q : Subgroup G)).symm.trans (transport p (Q.equiv P)))
  simp_rw [hc]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  rfl
