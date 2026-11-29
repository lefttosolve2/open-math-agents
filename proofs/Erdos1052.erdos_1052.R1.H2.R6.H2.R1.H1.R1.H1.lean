import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1
import Mathlib

namespace Go1

lemma key (x q M p : ℕ) (hq : Odd q) (hM : (x + 1) * M = x ^ q + 1) (hp : p.Prime)
    (h1 : p ∣ x + 1) (h2 : p ∣ M) : p ∣ q := by
  have hZ : ((x : ℤ) + 1) * (M : ℤ) = ((x : ℤ) + 1) * ∑ i ∈ Finset.range q, (-(x : ℤ)) ^ i := by
    have h := mul_geom_sum (-(x : ℤ)) q
    have hM' : ((x : ℤ) + 1) * (M : ℤ) = (x : ℤ) ^ q + 1 := by exact_mod_cast hM
    rw [hM']
    have h' : (-(x:ℤ))^q = -((x:ℤ)^q) := hq.neg_pow _
    rw [h'] at h
    linear_combination h
  have hx0 : (x : ℤ) + 1 ≠ 0 := by positivity
  have hMQ : (M : ℤ) = ∑ i ∈ Finset.range q, (-(x : ℤ)) ^ i := mul_left_cancel₀ hx0 hZ
  have hc : ((M : ℤ) : ZMod p) = ((∑ i ∈ Finset.range q, (-(x : ℤ)) ^ i : ℤ) : ZMod p) := by
    rw [hMQ]
  have hx1 : (x : ZMod p) = -1 := by
    have h3 : ((x + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h1
    push_cast at h3
    linear_combination h3
  have hM0 : (M : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h2
  push_cast at hc
  rw [hM0, hx1] at hc
  have hc2 : (q : ZMod p) = 0 := by
    rw [hc]; simp
  exact (ZMod.natCast_eq_zero_iff _ _).mp hc2

lemma pow3 : ∀ n : ℕ, 2 ≤ n → 2 * n + 2 ≤ 3 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

lemma main1 : ∀ x q : ℕ, 3 ≤ x → Odd x → q.Prime → q ≠ 2 → q ∣ 1 + x ^ q →
    ∃ p : ℕ, p.Prime ∧ 2 * q ∣ p - 1 ∧ q ^ 2 * p ∣ 1 + x ^ q := by
  intro x q hx hxo hq hq2 hd
  have := Fact.mk hq
  have hqo : Odd q := hq.odd_of_ne_two hq2
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hqx : q ∣ x + 1 := by
    have h0 : ((1 + x ^ q : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    rw [ZMod.pow_card] at h0
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination h0
  have hqnx : ¬ q ∣ x := by
    intro h
    have h1 : q ∣ 1 := (Nat.dvd_add_right h).mp hqx
    exact hq.one_lt.ne' (Nat.dvd_one.mp h1)
  obtain ⟨M, hM⟩ : x + 1 ∣ x ^ q + 1 := by
    have h1 := Odd.nat_add_dvd_pow_add_pow x 1 hqo
    simpa using h1
  have hM' : (x + 1) * M = x ^ q + 1 := hM.symm
  have hM0 : M ≠ 0 := by rintro rfl; simp at hM
  have hlte : padicValNat q (x ^ q + 1) = padicValNat q (x + 1) + 1 := by
    have h1 := padicValNat.pow_add_pow (p := q) hqo (x := x) (y := 1) hqx hqnx hqo
    simpa using h1
  have hvM : padicValNat q M = 1 := by
    rw [hM, padicValNat.mul (by omega) hM0] at hlte
    omega
  have hqM : q ∣ M := dvd_of_one_le_padicValNat (by omega)
  obtain ⟨m, hm⟩ := hqM
  have hqm : ¬ q ∣ m := by
    rintro ⟨c, hc⟩
    have h1 : q ^ 2 ∣ M := ⟨c, by rw [hm, hc]; ring⟩
    have h2 := (padicValNat_dvd_iff_le hM0).mp h1
    omega
  have hm1 : m ≠ 1 := by
    rintro rfl
    have h3 := pow3 (q - 1) (by omega)
    have h4 : x * (2 * (q - 1) + 2) ≤ x * x ^ (q - 1) :=
      Nat.mul_le_mul_left _ (h3.trans (Nat.pow_le_pow_left hx _))
    have h5 : x * x ^ (q - 1) = x ^ q := by
      rw [← pow_succ']; congr 1; omega
    have h7 : 2 * (q - 1) + 2 = 2 * q := by omega
    rw [h7, h5] at h4
    have h6 : 3 * q ≤ x * q := Nat.mul_le_mul_right _ hx
    rw [hm] at hM
    nlinarith [h4, h6, hM]
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
  have := Fact.mk hp
  have hpq : p ≠ q := by rintro rfl; exact hqm hpm
  have hpM : p ∣ M := hm ▸ Dvd.dvd.mul_left hpm q
  have hkey : p ∣ x + 1 → False := by
    intro h
    have h1 := key x q M p hqo hM' hp h hpM
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h1)
  have hp2 : p ≠ 2 := by
    rintro rfl
    apply hkey
    obtain ⟨k, hk⟩ := hxo
    exact ⟨k + 1, by omega⟩
  have hxq : (x : ZMod p) ^ q = -1 := by
    have h1 : ((x ^ q + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hM ▸ Dvd.dvd.mul_left hpM _)
    push_cast at h1
    linear_combination h1
  have hne : (1 : ZMod p) ≠ -1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h
    have h3 := (ZMod.natCast_eq_zero_iff _ _).mp h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h3)
  have hord : orderOf (x : ZMod p) = 2 * q := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
    · rw [mul_comm, pow_mul, hxq]; norm_num
    · intro r hr hrd
      rcases (Nat.Prime.dvd_mul hr).mp hrd with h | h
      · have h1 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h
        rw [h1, Nat.mul_div_cancel_left _ (by norm_num), hxq]
        exact fun h => hne h.symm
      · have h1 : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp h
        rw [h1, Nat.mul_div_cancel _ hq.pos]
        intro h2
        obtain ⟨k, hk⟩ := hqo
        have h3 : (x : ZMod p) ^ (2 * k + 1) = x := by
          rw [pow_succ, pow_mul, h2, one_pow, one_mul]
        rw [hk, h3] at hxq
        apply hkey
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        push_cast
        rw [hxq]; ring
  have hx0 : (x : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow hq.ne_zero] at hxq
    exact hne (by linear_combination 2 * hxq)
  refine ⟨p, hp, ?_, ?_⟩
  · rw [← hord]; exact ZMod.orderOf_dvd_card_sub_one hx0
  · obtain ⟨a, ha⟩ := hqx
    obtain ⟨b, hb⟩ := hpm
    refine ⟨a * b, ?_⟩
    rw [add_comm, hM, ha, hm, hb]; ring

end Go1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H1_R1.H1 := by
  intro x q hx hxo hq hq2 hd
  exact Go1.main1 x q hx hxo hq hq2 hd
