import OMAStatements.S_mo_162643
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_162643.main := by
  intro G _ _ H K hHK hKG _ hφ hs
  obtain ⟨φ, _⟩ := hφ
  have hN : K.normalCore = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K.normalCore inferInstance with h | h
    · exact h
    · exfalso
      have : K = ⊤ := top_le_iff.mp (h ▸ K.normalCore_le)
      exact hKG.ne this
  have h1 : Nat.card (K ⧸ (H.subgroupOf K).normalCore) = Nat.card (G ⧸ K.normalCore) :=
    Nat.card_congr φ.toEquiv
  have h2 : Nat.card (G ⧸ K.normalCore) = Nat.card G := by
    have : Nat.card (G ⧸ K.normalCore) = K.normalCore.index := rfl
    rw [this, hN, Subgroup.index_bot]
  have h3 : Nat.card (K ⧸ (H.subgroupOf K).normalCore) ≤ Nat.card K :=
    Nat.card_le_card_of_surjective _ (QuotientGroup.mk_surjective)
  have h4 : Nat.card K < Nat.card G := by
    have hm := K.card_mul_index
    have hi : K.index ≠ 1 := by
      rw [Ne, Subgroup.index_eq_one]; exact hKG.ne
    have hpos : 0 < Nat.card K := Nat.card_pos
    have hi0 : K.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have : 2 ≤ K.index := by omega
    nlinarith
  omega
