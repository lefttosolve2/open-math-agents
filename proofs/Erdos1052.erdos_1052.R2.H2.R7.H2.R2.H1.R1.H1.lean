import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H1_R1.H1 := by
  intro T k h n hT hn
  set N := (19 ^ k * 181 ^ h) * ∏ p ∈ T, p with hN
  have hN0 : N ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
    exact Finset.prod_ne_zero_iff.mpr (fun p hp => (hT p hp).1.ne_zero)
  have hprime : ∀ p, p.Prime → p ∣ N → p % 3 = 1 := by
    intro p hp hpN
    rcases (Nat.Prime.dvd_mul hp).mp hpN with h1 | h1
    · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19)).mp
          (hp.dvd_of_dvd_pow h2)
        subst this; norm_num
      · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 181)).mp
          (hp.dvd_of_dvd_pow h2)
        subst this; norm_num
    · obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp h1
      have := (Nat.prime_dvd_prime_iff_eq hp (hT q hq).1).mp hpq
      subst this; exact (hT p hq).2
  have key : ∀ m, m ∣ N → m % 3 = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      have hm0 : m ≠ 0 := by rintro rfl; exact hN0 (zero_dvd_iff.mp hm)
      by_cases h1 : m = 1
      · subst h1; rfl
      · have hp := Nat.minFac_prime h1
        have hpm := Nat.minFac_dvd m
        have hdec : m = m.minFac * (m / m.minFac) := (Nat.mul_div_cancel' hpm).symm
        have hlt : m / m.minFac < m := Nat.div_lt_self (by omega) hp.one_lt
        have hq : m / m.minFac ∣ N := (Nat.div_dvd_of_dvd hpm).trans hm
        have h3 := ih _ hlt hq
        have h4 := hprime _ hp (hpm.trans hm)
        rw [hdec, Nat.mul_mod, h3, h4]
  exact key n hn
