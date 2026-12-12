import OMAStatements.S_mo_403372

open OMA.S_mo_403372


namespace OMA.S_mo_403372

lemma card_filter_ne_two {n : ℕ} [NeZero n] (a b : ZMod n) (hab : a ≠ b) :
    (Finset.univ.filter fun x : ZMod n => x ≠ a ∧ x ≠ b).card = n - 2 := by
  classical
  have h : (Finset.univ.filter fun x : ZMod n => x ≠ a ∧ x ≠ b) =
      (Finset.univ.erase a).erase b := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    tauto
  rw [h, Finset.card_erase_of_mem, Finset.card_erase_of_mem]
  · rw [Finset.card_univ, ZMod.card]
    omega
  · simp
  · exact Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩

end OMA.S_mo_403372

theorem OMA.solution : type_of% @OMA.S_mo_403372.main := by
  intro p q _ _ hpq a b c d hab hcd
  classical
  let e : ZMod (p * q) ≃ ZMod p × ZMod q := (ZMod.chineseRemainder hpq).toEquiv
  have himage : (survivors p q hpq a b c d).image e =
      Finset.univ.filter fun x : ZMod p × ZMod q =>
        x.1 ≠ a ∧ x.1 ≠ b ∧ x.2 ≠ c ∧ x.2 ≠ d := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      simpa [survivors, e] using hy
    · intro hx
      refine Finset.mem_image.mpr ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      simpa [survivors, e] using hx
  rw [← Finset.card_image_of_injective (survivors p q hpq a b c d) e.injective, himage]
  have hfilter :
      (Finset.univ.filter fun x : ZMod p × ZMod q =>
        x.1 ≠ a ∧ x.1 ≠ b ∧ x.2 ≠ c ∧ x.2 ≠ d) =
      (Finset.univ.filter fun x : ZMod p => x ≠ a ∧ x ≠ b) ×ˢ
        (Finset.univ.filter fun x : ZMod q => x ≠ c ∧ x ≠ d) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    tauto
  rw [hfilter, Finset.card_product]
  rw [card_filter_ne_two a b hab, card_filter_ne_two c d hcd]
