import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1

-- A primitive divisor at index twice p supplies a prime of the indicated order.
def H1 : Prop :=
  ∀ x p : ℕ, 2 ≤ x → p.Prime → 3 < p →
    ∃ r : ℕ, r.Prime ∧ r ∣ 1 + x ^ p ∧ 2 * p ∣ r - 1

-- Bound the smaller prime in a pair of component divisors linked by congruence.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ q ∈ n.primeFactors, ∀ p r : ℕ, p.Prime → r.Prime →
      p ∣ 1 + q ^ n.factorization q → r ∣ 1 + q ^ n.factorization q →
      2 * p ∣ r - 1 → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H1_R2.H1 := by
  rintro h ⟨B, hb⟩
  refine ⟨max 3 B, ?_⟩
  intro n hn hf q hq p hp _ he hd
  by_cases hs : p ≤ 3
  · exact hs.trans (le_max_left _ _)
  obtain ⟨m, hm⟩ := he
  have ha := Nat.mem_primeFactors.mp hq
  have hnz : n.factorization q ≠ 0 := Finsupp.mem_support_iff.mp
    (show q ∈ n.factorization.support from hq)
  have hmpos : 0 < m := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hm
    exact hnz hm
  have hx : 2 ≤ q ^ m := ha.1.two_le.trans (Nat.le_self_pow hmpos.ne' q)
  obtain ⟨r, hr, hrd, hcong⟩ := h (q ^ m) p hx hp (by omega)
  rw [← pow_mul, Nat.mul_comm m p, ← hm] at hrd
  exact (hb n hn hf q hq p r hp hr hd hrd hcong).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1
