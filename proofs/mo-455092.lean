import OMAStatements.S_mo_455092

theorem OMA.solution : type_of% @OMA.S_mo_455092.main := by
  classical
  intro H
  let G := Multiplicative (ZMod 3)
  letI : TopologicalSpace G := ⊥
  letI : DiscreteTopology G := ⟨rfl⟩
  let a : G := Multiplicative.ofAdd 1
  let Q (b : G) := ∃ h : G ≃ₜ G, ∀ x : G, h (a*x) = b*h x
  have hiff (b : G) : Q b ↔ b ≠ 1 := by
    constructor
    · rintro ⟨h,hh⟩ rfl
      have h' := h.injective (by simpa using hh 1 : h a = h 1)
      exact (by decide : a ≠ 1) h'
    · intro hb
      have casesb : ∀ z : ZMod 3, z ≠ 0 → z = 1 ∨ z = -1 := by decide
      rcases casesb b.toAdd hb with h|h
      · refine ⟨Homeomorph.refl _,fun x => ?_⟩
        change (1:ZMod 3)+x.toAdd = b.toAdd+x.toAdd
        rw [h]
      · let invH : G ≃ₜ G := ⟨Equiv.inv G,continuous_of_discreteTopology,continuous_of_discreteTopology⟩
        refine ⟨invH,fun x => ?_⟩
        change -(1+x.toAdd) = b.toAdd+ -x.toAdd
        rw [h]; ring
  obtain ⟨C,⟨eqv⟩⟩ := H G a
  have ec := Equiv.subtypeEquivRight hiff
  have hcard : Nat.card C = 2 := by
    rw [← Nat.card_congr eqv,Nat.card_congr ec]
    change Nat.card {b : G // b ≠ 1} = 2
    rw [Nat.card_eq_fintype_card]
    decide
  have hd := C.card_subgroup_dvd_card
  rw [hcard] at hd
  exact (by decide : ¬ 2 ∣ 3) (by simpa [G,Nat.card_eq_fintype_card] using hd)

