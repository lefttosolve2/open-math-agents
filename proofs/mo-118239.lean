import OMAStatements.S_mo_118239

open OMA.S_mo_118239

theorem OMA.solution : type_of% @OMA.S_mo_118239.main := by
  intro p t hp ht htp
  let A := interval p t
  let B := A.image (fun a => a⁻¹)
  have hA : A.card = t := by
    change ((Finset.Icc 1 t).image (fun a : ℕ => (a : ZMod p))).card = t
    rw [Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro a ha b hb hab
      have ha' : a < p := lt_of_le_of_lt (Finset.mem_Icc.mp ha).2 htp
      have hb' : b < p := lt_of_le_of_lt (Finset.mem_Icc.mp hb).2 htp
      simpa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb']
        using congrArg ZMod.val hab
  have hB : B.card = t := by rw [Finset.card_image_of_injective _ inv_injective, hA]
  have hzero : (0 : ZMod p) ∉ A := by
    change (0 : ZMod p) ∉ (Finset.Icc 1 t).image (fun a : ℕ => (a : ZMod p))
    intro h
    obtain ⟨a, ha, hea⟩ := Finset.mem_image.mp h
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp ha
    have haz := congrArg ZMod.val hea
    rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt ha₂ htp), ZMod.val_zero] at haz
    omega
  have hzeroB : (0 : ZMod p) ∉ B := by
    intro h
    obtain ⟨a, ha, hz⟩ := Finset.mem_image.mp h
    exact hzero (inv_eq_zero.mp hz ▸ ha)
  have hU : (A ∪ B).card ≤ p - 1 := by
    have hs : A ∪ B ⊆ (Finset.univ : Finset (ZMod p)).erase 0 := by
      intro a ha
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      exact (Finset.mem_union.mp ha).elim hzero hzeroB
    simpa [Finset.card_erase_of_mem (Finset.mem_univ _), ZMod.card]
      using Finset.card_le_card hs
  have hI : inversePairs p t = A ∩ B := by
    ext a
    change (a ∈ A.filter fun x => x⁻¹ ∈ A) ↔ a ∈ A ∩ B
    simp only [Finset.mem_filter, Finset.mem_inter]
    apply and_congr_right
    intro _
    constructor
    · intro h
      exact Finset.mem_image.mpr ⟨a⁻¹, h, inv_inv _⟩
    · rintro h
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
      simpa using hb
  rw [max_le_iff, hI]
  constructor
  · apply Finset.one_le_card.mpr
    have h₁ : (1 : ZMod p) ∈ A := by
      exact Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩, Nat.cast_one⟩
    exact ⟨1, Finset.mem_inter.mpr
      ⟨h₁, Finset.mem_image.mpr ⟨1, h₁, inv_one⟩⟩⟩
  · have h := Finset.card_union_add_card_inter A B
    omega
