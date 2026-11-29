import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R2
import Mathlib.NumberTheory.Multiplicity

/-! Multiplicative order modulo an odd prime and lifting the exponent for odd powers. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R2.H1 := by
  constructor
  · intro q a₁ hq hq₂ h₁
    let _ : Fact q.Prime := ⟨hq⟩
    let x : ZMod q := 2
    have cast_iff (a : ℕ) : q ∣ 2 ^ a + 1 ↔ x ^ a = -1 := by
      rw [← ZMod.natCast_eq_zero_iff, ← add_eq_zero_iff_eq_neg]
      simp [x]
    have hneg : (-1 : ZMod q) ≠ 1 := by
      simpa only [ne_eq, neg_one_eq_one_iff, ZMod.ringChar_zmod_n] using hq₂
    have twice (a : ℕ) (ha : x ^ a = -1) : orderOf x ∣ 2 * a := by
      apply orderOf_dvd_of_pow_eq_one
      rw [Nat.mul_comm, pow_mul, ha]
      norm_num
    have hx₁ := (cast_iff a₁).mp h₁
    have ha₁ : a₁ ≠ 0 := by
      rintro rfl
      exact hneg (by simpa using hx₁.symm)
    have ho : orderOf x ≠ 0 := (Nat.pos_of_dvd_of_pos (twice a₁ hx₁) (by positivity)).ne'
    have heven := orderOf_pow_dvd (x := x) a₁
    rw [hx₁, orderOf_neg_one, ZMod.ringChar_zmod_n, if_neg hq₂] at heven
    let d := orderOf x / 2
    have hd : 2 * d = orderOf x := Nat.mul_div_cancel' heven
    have hxd : x ^ d = -1 := (CharP.orderOf_eq_two_iff q hq₂).mp
      (orderOf_pow_orderOf_div ho heven)
    refine ⟨d, by omega, (cast_iff d).mpr hxd, ?_⟩
    intro a
    rw [cast_iff]
    constructor
    · intro ha
      have h := twice a ha
      rw [← hd] at h
      obtain ⟨m, rfl⟩ := (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h)
      rw [pow_mul, hxd] at ha
      exact ⟨m, (neg_one_pow_eq_neg_one_iff_odd hneg).mp ha, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      rw [pow_mul, hxd, hm.neg_one_pow]
  · intro p X m hp hp₂ _ hX hm
    let _ : Fact p.Prime := ⟨hp⟩
    have hn : ¬ p ∣ X := fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp hX)
    simpa [Nat.factorization_def _ hp] using
      (padicValNat.pow_add_pow (hp.odd_of_ne_two hp₂) hX hn hm)
