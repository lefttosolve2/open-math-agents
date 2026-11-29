import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1_H2_R2_H1_R2.H1 := by
  intro a p r ha5 _hae hp hr _hp4 hr4 h2p hr1
  have hp0 : 0 < p := hp.pos
  have hr2 : 2 ≤ r := hr.two_le
  obtain ⟨w, hw⟩ := h2p
  have hwdiv : (r + 1) / (2 * p) = w := by
    rw [hw]
    exact Nat.mul_div_cancel_left w (by omega)
  rw [hwdiv]
  rw [mul_assoc] at hw
  refine ⟨?_, ?_, ?_⟩
  · -- the Fermat factor 2 ^ (2 ^ s) + 1 divides 2 ^ a + 1, since a = 2 ^ s * m with m odd
    have ha0 : a ≠ 0 := by omega
    have hdecomp : 2 ^ a.factorization 2 * (a / 2 ^ a.factorization 2) = a :=
      Nat.ordProj_mul_ordCompl_eq_self a 2
    have hodd : Odd (a / 2 ^ a.factorization 2) :=
      Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two ha0)
    have key := Odd.nat_add_dvd_pow_add_pow (2 ^ 2 ^ a.factorization 2) 1 hodd
    rw [one_pow, ← pow_mul, hdecomp] at key
    exact key
  · -- (r + 1) % 4 = 2 forces w odd
    rcases Nat.even_or_odd w with ⟨k, hk⟩ | hodd
    · exfalso
      have h4 : r + 1 = 4 * (p * k) := by rw [hw, hk]; ring
      omega
    · exact hodd
  · -- 2 ^ t divides p + 1 and p * w - 1, hence (p + 1) * w - (p * w - 1) = w + 1
    have h1 : 2 ^ min ((1 + p).factorization 2) (a.factorization 2) ∣ p + 1 := by
      rw [add_comm p 1]
      exact (pow_dvd_pow 2 (min_le_left _ _)).trans (Nat.ordProj_dvd (1 + p) 2)
    have hrw : r - 1 = 2 * (p * w - 1) := by omega
    have h2s : 2 ^ a.factorization 2 ∣ p * w - 1 := by
      rw [hrw, pow_succ, mul_comm (2 ^ a.factorization 2) 2] at hr1
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hr1
    have h2 : 2 ^ min ((1 + p).factorization 2) (a.factorization 2) ∣ p * w - 1 :=
      (pow_dvd_pow 2 (min_le_right _ _)).trans h2s
    have h3 := Nat.dvd_sub (dvd_mul_of_dvd_left h1 w) h2
    have hid : (p + 1) * w - (p * w - 1) = w + 1 := by
      rw [add_mul, one_mul]
      omega
    rw [hid] at h3
    exact h3
