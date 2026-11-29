import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2.H1 := by
  intro p q r hp hodd hr hdvd
  rcases hr with ⟨k, rfl⟩
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hzero : ((1 + q ^ (k + k) : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (1 + q ^ (k + k)) p).mpr hdvd
  set x : ZMod p := (q : ZMod p) ^ k
  have hx2 : x ^ 2 = -1 := by
    have hpow : (q : ZMod p) ^ (k + k) = x ^ 2 := by
      change (q : ZMod p) ^ (k + k) = ((q : ZMod p) ^ k) ^ 2
      rw [pow_add, sq]
    push_cast at hzero
    rw [hpow] at hzero
    exact eq_neg_of_add_eq_zero_right hzero
  have hx4 : x ^ 4 = 1 := by
    calc
      x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hx2]
      _ = 1 := by norm_num
  have hx2_ne1 : x ^ 2 ≠ 1 := by
    intro h1
    rw [hx2] at h1
    have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
      have : (-1 : ZMod p) + 1 = 1 + 1 := congrArg (· + 1) h1
      simpa [one_add_one_eq_two] using this.symm
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd2
    omega
  have hx_ne0 : x ≠ 0 := by
    intro h0
    rw [h0] at hx2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hx2
    exact neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0) hx2.symm
  have hd4 : orderOf x ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hx4
  have hnd2 : ¬ orderOf x ∣ 2 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    exact hx2_ne1
  have hord4 : orderOf x = 4 := by
    have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hd4
    have hpos : 0 < orderOf x := by
      by_contra h0
      have h0' : orderOf x = 0 := by omega
      rw [h0', zero_dvd_iff] at hd4
      omega
    interval_cases h : orderOf x
    · exact absurd (by decide : 1 ∣ 2) hnd2
    · exact absurd (by decide : 2 ∣ 2) hnd2
    · exact absurd hd4 (by decide)
    · rfl
  have hd_p1 : orderOf x ∣ p - 1 :=
    orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hx_ne0)
  rw [hord4] at hd_p1
  omega
