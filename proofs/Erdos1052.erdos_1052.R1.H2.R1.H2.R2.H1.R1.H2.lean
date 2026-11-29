import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H1.R1
-- Credit: @defvs

namespace Aux_oddpart_x6

theorem two_pow_add_one_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat ha
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
    exact Finset.dvd_prod_of_mem _ h2mem
  rw [hfac, add_comm] at hd
  have hodd : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 := by
    rw [Nat.coprime_two_right]
    exact (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ padicValNat 2 n) :=
    Nat.Coprime.pow_right _ hodd
  have h1 : 2 ^ padicValNat 2 n + 1 ∣ n := hodd.dvd_of_dvd_mul_left hd
  have hn : 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) = n :=
    Nat.mul_div_cancel' pow_padicValNat_dvd
  have h1' : 2 ^ padicValNat 2 n + 1 ∣ 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) := by
    rw [hn]
    exact h1
  exact hcop.dvd_of_dvd_mul_left h1'

theorem cross {a : ℕ} {S P : Finset ℕ} {e : ℕ → ℕ}
    (heq : (1 + 2 ^ a) * (∏ q ∈ S, (1 + q ^ e q)) * (∏ p ∈ P, (1 + p)) =
      2 ^ (a + 1) * (∏ q ∈ S, q ^ e q) * (∏ p ∈ P, p)) :
    ∀ q ∈ S, q ^ e q ∣
      (1 + 2 ^ a) * (∏ r ∈ S.erase q, (1 + r ^ e r)) * (∏ p ∈ P, (1 + p)) := by
  intro q hq
  have hR : q ^ e q ∣ 2 ^ (a + 1) * (∏ q ∈ S, q ^ e q) * (∏ p ∈ P, p) :=
    Dvd.dvd.mul_right (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hq) _) _
  rw [← heq, ← Finset.mul_prod_erase S _ hq] at hR
  have hc : Nat.Coprime (q ^ e q) (1 + q ^ e q) :=
    Nat.coprime_add_self_right.mpr (Nat.coprime_one_right _)
  refine hc.dvd_of_dvd_mul_left ?_
  have : (1 + 2 ^ a) * ((1 + q ^ e q) * ∏ r ∈ S.erase q, (1 + r ^ e r)) * (∏ p ∈ P, (1 + p)) =
      (1 + q ^ e q) * ((1 + 2 ^ a) * (∏ r ∈ S.erase q, (1 + r ^ e r)) * (∏ p ∈ P, (1 + p))) := by
    ring
  rwa [this] at hR

theorem odd_prime_of_ne_pow {m : ℕ} (hm : m ≠ 0) (h : m ≠ 2 ^ m.factorization 2) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ m := by
  have hc1 : m / 2 ^ m.factorization 2 ≠ 1 := by
    intro h1
    apply h
    have := Nat.ordProj_mul_ordCompl_eq_self m 2
    rw [h1, mul_one] at this
    exact this.symm
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hc1
  refine ⟨r, hr, ?_, hrd.trans (Nat.ordCompl_dvd m 2)⟩
  rintro rfl
  exact Nat.not_dvd_ordCompl Nat.prime_two hm hrd

theorem v2_one_add_pow_of_mod8 {z e : ℕ} (hz : z % 8 = 1) : (1 + z ^ e).factorization 2 = 1 := by
  have hpow : z ^ e % 8 = 1 := by
    rw [Nat.pow_mod, hz, one_pow]
    norm_num
  obtain ⟨k, hk⟩ : ∃ k, 1 + z ^ e = 2 * (4 * k + 1) := ⟨z ^ e / 8, by omega⟩
  have hk0 : 4 * k + 1 ≠ 0 := by omega
  rw [hk, Nat.factorization_mul (by norm_num) hk0, Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by omega)]

end Aux_oddpart_x6

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro n hn ha S _ P heq
  exact ⟨Aux_oddpart_x6.two_pow_add_one_dvd hn (by omega), Aux_oddpart_x6.cross heq⟩
