import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3

-- Step Erdos1052.erdos_1052.R3.H2.R14.H3.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R14.H3.R3
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R3_H2_R14_H3_R3_H1

open EuclideanGeometry 
open scoped BigOperators Classical

private lemma od_m3 (p e : ℕ) (h : p % 3 = 2 ∧ Odd e) : 3 ∣ 1 + p ^ e := by
  obtain ⟨h2, s, rfl⟩ := h
  have h4 : 4 ^ s % 3 = 1 := by (rw [Nat.pow_mod]) <;> norm_num
  have hm : p ^ (2 * s + 1) % 3 = 2 := by
    rw [Nat.pow_mod, h2, pow_succ, pow_mul]
    norm_num
    omega
  exact Nat.dvd_of_mod_eq_zero (by omega)

theorem leaf : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3.H1
  intro P r e hP hr hr2 hrP he hdvd
  have hP2 : P ≠ 2 := by
    rintro rfl
    have := hr.two_le
    omega
  have hP3 : 2 < P := by have := hP.two_le; omega
  haveI : Fact P.Prime := ⟨hP⟩
  haveI : Fact (2 < P) := ⟨hP3⟩
  have hx : ((r : ZMod P)) ^ e = -1 := by
    have h0 : ((1 + r ^ e : ℕ) : ZMod P) = 0 := by
      first
        | exact (CharP.cast_eq_zero_iff (ZMod P) P _).mpr hdvd
        | exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    push_cast at h0
    linear_combination h0
  have hne : (-1 : ZMod P) ≠ 1 := ZMod.neg_one_ne_one
  have hx2 : ((r : ZMod P)) ^ (2 * e) = 1 := by rw [mul_comm, pow_mul, hx]; norm_num
  have hm2 : orderOf (r : ZMod P) ∣ 2 * e := orderOf_dvd_of_pow_eq_one hx2
  have hme : ¬ orderOf (r : ZMod P) ∣ e := by
    intro h
    have := (orderOf_dvd_iff_pow_eq_one.mp h)
    rw [hx] at this
    exact hne this
  set m := orderOf (r : ZMod P) with hm
  have hmeven : 2 ∣ m := by
    by_contra hodd
    have hcop : Nat.Coprime m 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd |>.symm
    exact hme (hcop.dvd_of_dvd_mul_left hm2)
  obtain ⟨d, hd⟩ := hmeven
  have hde : d ∣ e := by
    rw [hd] at hm2
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hm2
  obtain ⟨j, hj⟩ := hde
  have hjodd : Odd j := by
    rcases Nat.even_or_odd j with ⟨i, hi⟩ | ho
    · exfalso
      apply hme
      rw [hd, hj, hi]
      exact ⟨i, by ring⟩
    · exact ho
  obtain ⟨k, hk⟩ := hjodd
  refine ⟨d, k, ?_, hd, by rw [hj, hk]⟩
  by_contra hd2
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hd
    rw [hd] at hm2
    simp at hm2
    omega
  have hd1 : d = 1 := by omega
  rw [hd1] at hd
  have hsq : ((r : ZMod P)) ^ 2 = 1 := by
    have := pow_orderOf_eq_one (r : ZMod P)
    rw [← hm, hd] at this
    simpa using this
  have hcases : (r : ZMod P) = 1 ∨ (r : ZMod P) = -1 := by
    rw [sq] at hsq
    exact mul_self_eq_one_iff.mp hsq
  rcases hcases with h1 | h1
  · rw [h1, one_pow] at hx
    exact hne hx.symm
  · have hz : ((r + 1 : ℕ) : ZMod P) = 0 := by push_cast; rw [h1]; ring
    have hPd : P ∣ r + 1 := by
      first
        | exact (CharP.cast_eq_zero_iff (ZMod P) P _).mp hz
        | exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hz
    obtain ⟨c, hc⟩ := hPd
    rcases (show c = 0 ∨ c = 1 ∨ 2 ≤ c by omega) with hc0 | hc1 | hc2
    · rw [hc0] at hc; omega
    · rw [hc1] at hc
      have hev : Even P := ⟨(r + 1) / 2, by
        have := hr.eq_one_or_self_of_dvd 2
        rcases hr.eq_two_or_odd with h | h
        · exact absurd h hr2
        · omega⟩
      exact hP2 ((Nat.Prime.even_iff hP).mp hev)
    · have : P * 2 ≤ P * c := Nat.mul_le_mul_left P hc2
      omega

end ODStep_Erdos1052_erdos_1052_R3_H2_R14_H3_R3_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3.H1 := ODStep_Erdos1052_erdos_1052_R3_H2_R14_H3_R3_H1.leaf
