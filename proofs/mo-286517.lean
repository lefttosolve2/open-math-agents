import OMAStatements.S_mo_286517
import Mathlib

private theorem key {F : Type*} [Field F] [CharP F 2] (a b c d : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : a + b + c + d = 0) (h2 : a⁻¹ + b⁻¹ + c⁻¹ + d⁻¹ = 0) : False := by
  have two : (2 : F) = 0 := CharTwo.two_eq_zero
  have hs : a + b = c + d := by linear_combination h1 - (c + d) * two
  have hs0 : a + b ≠ 0 := by
    intro h; apply hab; linear_combination h - b * two
  have h2' : a⁻¹ + b⁻¹ = c⁻¹ + d⁻¹ := by linear_combination h2 - (c⁻¹ + d⁻¹) * two
  have e1 : a⁻¹ + b⁻¹ = (a + b) / (a * b) := by field_simp; ring
  have e2 : c⁻¹ + d⁻¹ = (c + d) / (c * d) := by field_simp; ring
  rw [e1, e2, ← hs] at h2'
  have hp : a * b = c * d := by
    have := h2'
    field_simp at this
    exact this.symm
  have : (c - a) * (c - b) = 0 := by
    linear_combination (-c) * hs + hp
  rcases mul_eq_zero.mp this with h | h
  · exact hac (sub_eq_zero.mp h).symm
  · exact hbc (sub_eq_zero.mp h).symm

theorem OMA.solution : type_of% @OMA.S_mo_286517.main := by
  intro k hk
  refine ⟨by rw [Module.finrank_prod, GaloisField.finrank 2 hk]; ring, ?_⟩
  classical
  have : Fintype (GaloisField 2 k) := Fintype.ofFinite _
  refine ⟨(Finset.univ.erase 0).image fun x => (x, x⁻¹), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_eq_nat_card, GaloisField.card 2 k hk]
  · simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hab hac _ hbc _ _ h
    simp only [Prod.mk_add_mk, Prod.mk_eq_zero] at h
    refine key a b c d ha hb hc hd (fun e => hab (by rw [e])) (fun e => hac (by rw [e]))
      (fun e => hbc (by rw [e])) h.1 h.2
