import OMAStatements.S_oeis_a105880

open OMA.S_oeis_a105880

private theorem modThree : (-8 : ZMod 3) = 1 := by decide

theorem OMA.solution : type_of% @OMA.S_oeis_a105880.main := by
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases hp2 : p = 2
  · subst p
    have h1 : (-8 : ZMod 2) = 0 := by decide +revert
    have h2 : (-2 : ZMod 2) = 0 := by decide +revert
    simp [primitive, h1, h2, orderOf_zero]
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpodd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
  have hz : (-2 : ZMod p) ≠ 0 := by
    apply neg_ne_zero.mpr
    intro h
    have h' : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact (hp2 ((Nat.dvd_prime Nat.prime_two).mp h' |>.resolve_left hp.ne_one))
  have hcub : (-8 : ZMod p) = (-2 : ZMod p) ^ 3 := by ring
  have hle : orderOf (-2 : ZMod p) ≤ p - 1 :=
    Nat.le_of_dvd (by omega) (ZMod.orderOf_dvd_card_sub_one hz)
  have equiv : primitive p (-8) ↔ primitive p (-2) ∧ p % 3 ≠ 1 := by
    simp only [primitive, hcub]
    constructor
    · intro h
      have hd : p - 1 ∣ orderOf (-2 : ZMod p) := h ▸ orderOf_pow_dvd (x := (-2 : ZMod p)) 3
      have hroot : orderOf (-2 : ZMod p) = p - 1 :=
        le_antisymm hle (Nat.le_of_dvd (orderOf_pos_iff.mpr
          (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, by omega, ZMod.pow_card_sub_one_eq_one hz⟩)) hd)
      refine ⟨hroot, ?_⟩
      intro hmod
      have he : 3 * ((p - 1) / 3) = p - 1 := by omega
      have hpow : ((-2 : ZMod p) ^ 3) ^ ((p - 1) / 3) = 1 := by
        rw [← pow_mul, he, ZMod.pow_card_sub_one_eq_one hz]
      have hdiv := orderOf_dvd_of_pow_eq_one hpow
      rw [h] at hdiv
      have hpos : 0 < (p - 1) / 3 := by omega
      have := Nat.le_of_dvd hpos hdiv
      omega
    · rintro ⟨h, hmod⟩
      have hcop : (p - 1).Coprime 3 :=
        (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬ 3 ∣ p - 1)).symm
      have ho : (orderOf (-2 : ZMod p)).Coprime 3 := h ▸ hcop
      rw [ho.orderOf_pow, h]
  refine ⟨equiv, ?_⟩
  intro h
  obtain ⟨hroot, hm3⟩ := equiv.mp h
  have hns : ¬ IsSquare (-2 : ZMod p) := by
    rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := by rintro rfl; exact hz (by simpa only [zero_mul] using ha)
    have hpow : (-2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
      rw [ha, ← pow_two, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one ha0
    have hd := orderOf_dvd_of_pow_eq_one hpow
    change orderOf (-2 : ZMod p) = p - 1 at hroot
    rw [hroot] at hd
    have := Nat.le_of_dvd (by omega : 0 < (p - 1) / 2) hd
    omega
  rw [ZMod.exists_sq_eq_neg_two_iff hp2] at hns
  have hmod3 : p % 3 = 2 := by
    have hneq : p ≠ 3 := by
      intro he
      subst p
      simp [primitive, modThree] at h
    have hnd : ¬ 3 ∣ p := by
      intro hd
      exact hneq ((Nat.dvd_prime hp).mp hd |>.resolve_left (by decide : (3 : ℕ) ≠ 1)).symm
    omega
  have h8 : p % 8 = 5 ∨ p % 8 = 7 := by
    have hd : p % 8 % 2 = p % 2 := Nat.mod_mod_of_dvd p (by decide)
    omega
  have h24a : p % 24 % 8 = p % 8 := Nat.mod_mod_of_dvd p (by decide)
  have h24b : p % 24 % 3 = p % 3 := Nat.mod_mod_of_dvd p (by decide)
  have hbound : p % 24 < 24 := Nat.mod_lt _ (by decide)
  have hr : ∀ r : Fin 24, (r.val % 8 = 5 ∨ r.val % 8 = 7) → r.val % 3 = 2 →
      r.val = 5 ∨ r.val = 23 := by decide
  apply hr ⟨p % 24, hbound⟩
  · simpa only [h24a] using h8
  · simpa only [h24b] using hmod3
