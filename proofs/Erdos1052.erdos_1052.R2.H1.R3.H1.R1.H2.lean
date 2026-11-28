import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R3.H1.R1.H2

For every `q ∈ R`, `2 ≤ n.factorization q`, and coprimality of `q ^ e_q` with `1 + q ^ e_q`
forces `q ^ e_q` to divide the product of all other shifted prime-power factors.

Credit: @DPS0340
-/

namespace ProofR2H1R3H1R1H2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1.H2 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro _ hbal q hq
  obtain ⟨hqpf, _, hqne1⟩ := Finset.mem_filter.mp hq
  have hqpos : 0 < n.factorization q :=
    (Nat.prime_of_mem_primeFactors hqpf).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors hqpf)
  refine ⟨by omega, ?_⟩
  have hqdvd : q ^ n.factorization q ∣
      (1 + 2 ^ n.factorization 2) * (∏ r ∈ R, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p)) := by
    rw [hbal]
    exact ((Finset.dvd_prod_of_mem (fun r => r ^ n.factorization r) hq).mul_left _).mul_right _
  rw [← Finset.mul_prod_erase R (fun r => 1 + r ^ n.factorization r) hq] at hqdvd
  have hrearr : (1 + 2 ^ n.factorization 2) *
      ((1 + q ^ n.factorization q) * ∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p)) =
      (1 + q ^ n.factorization q) *
      ((1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) := by
    ring
  rw [hrearr] at hqdvd
  have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
    simpa [add_comm] using Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (q ^ n.factorization q))
  exact hcop.dvd_of_dvd_mul_left hqdvd

end ProofR2H1R3H1R1H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1.H2 :=
  ProofR2H1R3H1R1H2.h2
