import OMAStatements.S_mse_937193
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_937193.main := by
  intro G _ N _ H _ hc
  let f : H →* G ⧸ N := (QuotientGroup.mk' N).comp H.subtype
  have d1 : Nat.card f.range ∣ Nat.card H := Subgroup.card_range_dvd f
  have d2 : Nat.card f.range ∣ N.index := f.range.card_subgroup_dvd_card
  have d3 := Nat.dvd_gcd d1 d2
  rw [Nat.Coprime.gcd_eq_one hc, Nat.dvd_one] at d3
  have hb : f.range = ⊥ := Subgroup.card_eq_one.1 d3
  intro h hh
  have hm : f ⟨h, hh⟩ ∈ f.range := ⟨_, rfl⟩
  rw [hb] at hm
  have h1 := Subgroup.mem_bot.1 hm
  exact (QuotientGroup.eq_one_iff h).1 h1
