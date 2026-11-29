import OMAStatements.S_mo_162643
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_162643.main := by
  intro G _ _ H K _ hKtop _ hφ hsimple
  obtain ⟨φ, -⟩ := hφ
  have hcard := Nat.card_congr φ.toEquiv
  rcases hsimple.eq_bot_or_eq_top_of_normal K.normalCore inferInstance with hbot | htop
  · have h1 : Nat.card (G ⧸ K.normalCore) = Nat.card G := by
      rw [← Subgroup.index, hbot, Subgroup.index_bot]
    have h2 : Nat.card (K ⧸ (H.subgroupOf K).normalCore) ≤ Nat.card K := by
      rw [← Subgroup.index]
      exact Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_card _)
    have h3 : Nat.card K < Nat.card G := by
      have hle := Subgroup.card_le_card_group K
      have hne : Nat.card K ≠ Nat.card G := fun h =>
        (ne_of_lt hKtop) ((Subgroup.card_eq_iff_eq_top K).mp h)
      omega
    omega
  · have : K = ⊤ := top_le_iff.mp (htop ▸ Subgroup.normalCore_le K)
    exact (ne_of_lt hKtop) this
