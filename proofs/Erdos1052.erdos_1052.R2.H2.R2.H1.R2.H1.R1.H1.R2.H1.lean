import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R1_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R1.H1.R2.H1
-- Credit: @Lexovian

private lemma fact2_pow (k : ℕ) : (2 ^ k).factorization 2 = k := by
  rw [Nat.factorization_def _ Nat.prime_two]
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, padicValNat.mul (by positivity) (by norm_num),
      padicValNat.self (by norm_num), ih]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R1_H1_R2.H1 := by
  intro c a S hc ha _ hbal
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hb0 : 2 ^ a * c ≠ 0 := mul_ne_zero (by positivity) hc0
  have hc2 : ¬ 2 ∣ c := fun h2 =>
    Nat.not_even_iff_odd.mpr hc (even_iff_two_dvd.mpr h2)
  have h2_mem : 2 ∈ (2 ^ a * c).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c, hb0⟩
  have hfac2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hc2, add_zero, fact2_pow a]
  have hdvd_u : 1 + 2 ^ (2 ^ a * c).factorization 2 ∣
      ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) :=
    Finset.dvd_prod_of_mem (fun p => 1 + p ^ (2 ^ a * c).factorization p) h2_mem
  rw [hfac2, add_comm 1 (2 ^ a)] at hdvd_u
  have hdvd_rhs : 2 ^ a + 1 ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    calc 2 ^ a + 1 ∣ (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
        (∏ p ∈ S, (1 + p)) := dvd_mul_of_dvd_left hdvd_u _
      _ = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by rw [hbal]; ring
  have hnot2 : ¬ 2 ∣ 2 ^ a + 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    rw [pow_succ]
    omega
  have hcop2 : Nat.Coprime (2 ^ a + 1) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm
  exact (hcop2.pow_right (a + 1)).dvd_of_dvd_mul_left hdvd_rhs
