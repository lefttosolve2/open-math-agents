import OMAStatements.S_mo_187699

open OMA.S_mo_187699

theorem OMA.solution : type_of% @OMA.S_mo_187699.main := by
  intro p hp
  constructor
  · intro d hd
    exact hp.eq_one_or_self_of_dvd d hd
  · intro a b
    constructor
    · intro h
      by_cases hb : b = 0
      · left
        exact ⟨by simpa [hb] using h, hb⟩
      · right
        have hbpos : 0 < b := Nat.pos_of_ne_zero hb
        have hle : p * b ≤ p := by omega
        have hb_le : b ≤ 1 := by
          by_contra hcontra
          have hb2 : 2 ≤ b := by omega
          have hmul : p * 2 ≤ p * b := Nat.mul_le_mul (Nat.le_refl p) hb2
          have hppos : 0 < p := hp.pos
          omega
        have hb1 : b = 1 := by omega
        subst b
        exact ⟨by omega, rfl⟩
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · subst a
        subst b
        simp
      · subst a
        subst b
        simp
