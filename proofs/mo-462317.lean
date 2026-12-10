import OMAStatements.S_mo_462317

open OMA.S_mo_462317

theorem OMA.solution : type_of% @OMA.S_mo_462317.main := by
  refine ⟨?_, ?_⟩
  · intro L _ _ a b c hab habc
    have h : a = a ⊓ (b ⊔ c) := (inf_eq_left.mpr habc).symm
    rw [inf_sup_left, hab, bot_sup_eq] at h
    rw [h]
    exact inf_le_right
  · intro a b c h
    have hc : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr h
    have key : a ∣ b * c → a ∣ c := fun h2 => hc.dvd_of_dvd_mul_left h2
    refine ⟨⟨fun h2 => ?_, fun h2 => ?_⟩, key⟩
    · exact (key h2).trans (Int.dvd_lcm_right b c)
    · exact h2.trans (Int.coe_lcm_dvd (dvd_mul_right b c) (dvd_mul_left c b))
