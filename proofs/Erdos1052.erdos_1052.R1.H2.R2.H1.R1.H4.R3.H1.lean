import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R3
import Mathlib
/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R2.H1.R1.H4.R3.H1
Split the 2-adic valuation balance over `R` and `S` and prove `4 ∣ 1 + q ^ (2k + 1)` when `q % 4 = 3`.
Credit: @DPS0340
-/
namespace ProofR1H2R2H1R1H4R3H1
open OMA.R_Erdos1052_erdos_1052_R1
theorem h1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R3.H1 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have ha1 : 1 ≤ padicValNat 2 n := OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_dvd_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hodd_part : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [R, S, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint R S := Finset.disjoint_left.mpr fun p hpR hpS =>
    (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hv := congrArg (fun m : ℕ => m.factorization 2) (prod_eq_two_mul hn)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
    Nat.prime_two.factorization_self, haeq, ← Finset.add_sum_erase _ _ h2mem, haeq] at hv
  have hodd2 : (1 + 2 ^ padicValNat 2 n).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by
      have h2p : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
      omega)
  rw [hodd2, zero_add, hodd_part, Finset.sum_union hdisj] at hv
  have hS_eq : ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 :=
    Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  rw [hS_eq] at hv
  have hge : ∀ p ∈ n.primeFactors, p ≠ 2 → 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp h2
    obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two h2).pow (n := n.factorization p)
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
  have hgeR : ∀ q ∈ R, 1 ≤ (1 + q ^ n.factorization q).factorization 2 := by
    intro q hq
    obtain ⟨hpf, hq2, -⟩ := Finset.mem_filter.mp hq
    exact hge q hpf hq2
  have hgeS : ∀ p ∈ S, 1 ≤ (1 + p).factorization 2 := by
    intro p hp
    obtain ⟨hpf, hp2, h1⟩ := Finset.mem_filter.mp hp
    simpa only [h1, pow_one] using hge p hpf hp2
  have hR3 : ∀ q ∈ R, q % 4 = 3 → Odd (n.factorization q) → 2 ≤ (1 + q ^ n.factorization q).factorization 2 := by
    intro q _ hq4 ⟨k, hk⟩
    rw [hk]
    have hpow4 : q ^ (2 * k + 1) % 4 = 3 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, hq4, Nat.pow_mod (q ^ 2) k 4, Nat.pow_mod q 2 4, hq4]
      norm_num
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp (by omega)
  exact ⟨ha1, by omega, hgeR, hgeS, hR3⟩
end ProofR1H2R2H1R1H4R3H1
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R3.H1 :=
  ProofR1H2R2H1R1H4R3H1.h1
