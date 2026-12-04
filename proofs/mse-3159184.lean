import OMAStatements.S_mse_3159184
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3159184.main := by
  intro G _ _ N hN hcop
  haveI := hN
  rw [Subgroup.characteristic_iff_map_le]
  intro φ
  have hK : Nat.card (N.map φ.toMonoidHom) = Nat.card N := Subgroup.card_map_of_injective φ.injective
  have h1 : Nat.card ((N.map φ.toMonoidHom).map (QuotientGroup.mk' N)) ∣ Nat.card N := by
    rw [← hK]
    exact Subgroup.card_map_dvd _ _
  have h2 : Nat.card ((N.map φ.toMonoidHom).map (QuotientGroup.mk' N)) ∣ N.index := by
    rw [Subgroup.index_eq_card]
    exact Subgroup.card_subgroup_dvd_card _
  have h3 := Nat.eq_one_of_dvd_coprimes hcop h1 h2
  have h4 := Subgroup.eq_bot_of_card_eq _ h3
  rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h4
  exact h4
