import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R11.H1.R2.H3.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R11.H1.R2.H3.R1.H1.R1
-- Credit: @shayan621993

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H1_R1.H1 := by
  intro p hp hp3
  have h2p : ¬ 2 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 2 h with h | h <;> omega
  have h3p : ¬ 3 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  have h6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  have h9 : ¬ 9 ∣ 2 ^ p + 1 := by
    intro h
    have e : 2 ^ p = 2 ^ (p % 6) * (2 ^ 6) ^ (p / 6) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    have hm := Nat.mod_eq_zero_of_dvd h
    rw [e, Nat.add_mod, Nat.mul_mod, Nat.pow_mod (2 ^ 6)] at hm
    rcases h6 with h | h <;> rw [h] at hm <;> norm_num at hm
  obtain ⟨q, hq, hqN, hq3⟩ : ∃ q, q.Prime ∧ q ∣ 2 ^ p + 1 ∧ q ≠ 3 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a, hN⟩ : ∃ a, 2 ^ p + 1 = 3 ^ a :=
      ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by positivity) (fun hd hdn => hcon _ hd hdn)⟩
    have ha : 2 ≤ a := by
      by_contra ha
      push Not at ha
      have h32 : 2 ^ 5 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h33 : 2 ^ p + 1 ≤ 3 := by
        rw [hN]
        calc 3 ^ a ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 3 := by norm_num
      norm_num at h32
      linarith
    apply h9
    rw [hN]
    calc 9 = 3 ^ 2 := by norm_num
      _ ∣ 3 ^ a := pow_dvd_pow 3 ha
  have hq2 : q ≠ 2 := by
    rintro rfl
    have := (Nat.dvd_add_right (dvd_pow_self 2 hp.ne_zero)).mp hqN
    omega
  haveI := Fact.mk hq
  have hqgt : 2 < q := lt_of_le_of_ne hq.two_le (Ne.symm hq2)
  haveI : Fact (2 < q) := ⟨hqgt⟩
  have hneg : (2 : ZMod q) ^ p = -1 := by
    have h0 : ((2 ^ p + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqN
    push_cast at h0
    linear_combination h0
  have h1 : (2 : ZMod q) ^ (2 * p) = 1 := by
    rw [pow_mul', hneg]; norm_num
  have hne : (-1 : ZMod q) ≠ 1 := ZMod.neg_one_ne_one
  have hd : orderOf (2 : ZMod q) ∣ 2 * p := orderOf_dvd_of_pow_eq_one h1
  have hdp : ¬ orderOf (2 : ZMod q) ∣ p := fun h =>
    hne (hneg ▸ orderOf_dvd_iff_pow_eq_one.mp h)
  have hd2 : orderOf (2 : ZMod q) = 2 * p := by
    obtain ⟨d1, d2, hd1, hd2, e⟩ := Nat.dvd_mul.mp hd
    rcases hp.eq_one_or_self_of_dvd d2 hd2 with rfl | rfl
    · exfalso
      have hsq : (2 : ZMod q) ^ 2 = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (by rw [← e, mul_one]; exact hd1)
      have h3 : ((3 : ℕ) : ZMod q) = 0 := by
        push_cast; linear_combination hsq
      exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
        ((ZMod.natCast_eq_zero_iff _ _).mp h3))
    · rcases Nat.prime_two.eq_one_or_self_of_dvd d1 hd1 with rfl | rfl
      · exact absurd (by rw [← e, one_mul]) hdp
      · exact e.symm
  have h20 : (2 : ZMod q) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp this))
  have hdvd : 2 * p ∣ q - 1 := hd2 ▸ ZMod.orderOf_dvd_card_sub_one h20
  obtain ⟨k, hk⟩ := hdvd
  have hq1 : q = q - 1 + 1 := (Nat.sub_add_cancel hq.one_le).symm
  refine ⟨q, k, hq, ?_, ?_, hqN⟩
  · rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, mul_zero] at hk; omega
    · exact h
  · rw [hq1, hk]; ring
