import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R4.H2.R1.H1.R1.H1
-- Proof: a unitary perfect n satisfies prod over p | n of (1 + p^(v_p n)) = 2n (unitary_perfect_balance from
-- reduction Erdos1052.erdos_1052.R3.H2.R4). A prime p dividing n divides that product, hence one factor; the factor
-- at q = 2 is 1 + 2^(v_2 n), which p does not divide.

namespace OMA.Step_Erdos1052_R3_R4_R1_R1_H1

theorem factorLemma (n : ℕ) (hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    ∀ p ∈ n.primeFactors \ (1 + 2 ^ padicValNat 2 n).primeFactors,
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ p ∣ 1 + q ^ n.factorization q := by
  intro p hp
  rw [Finset.mem_sdiff] at hp
  obtain ⟨hpn, hpnot⟩ := hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpn
  have hdvd : p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [hbal]; exact Dvd.dvd.mul_left (Nat.dvd_of_mem_primeFactors hpn) 2
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).1 hdvd
  refine ⟨q, hq, ?_, hpq⟩
  rintro rfl
  apply hpnot
  rw [Nat.mem_primeFactors]
  refine ⟨hpr, ?_, by positivity⟩
  rwa [Nat.factorization_def n Nat.prime_two] at hpq

end OMA.Step_Erdos1052_R3_R4_R1_R1_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H1_R1.H1 := by
  intro n hn
  exact OMA.Step_Erdos1052_R3_R4_R1_R1_H1.factorLemma n
    (OMA.R_Erdos1052_erdos_1052_R3_H2_R4.unitary_perfect_balance hn)
