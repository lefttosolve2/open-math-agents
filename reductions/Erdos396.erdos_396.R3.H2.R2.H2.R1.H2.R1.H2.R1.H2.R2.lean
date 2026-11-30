import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2

open Finset

-- Choose a term of maximal p-adic order. At each prime-power level
-- the other multiples are spaced far enough apart to contribute at
-- most the corresponding quotient in the factorial of k.
def H1 : Prop :=
  ∀ n k p : ℕ, k < n → p.Prime → ∃ i ≤ k,
    ∑ j ∈ Icc 1 (Nat.log p n), (n / p ^ j - (n - (k + 1)) / p ^ j) ≤
      (k.factorial * (n - i)).factorization p

-- Seek consecutive individual divisors after reserving one factorial.
-- A product witness of length 2k+1 would supply this reserve from
-- the disjoint block of k terms below the tested interval.
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    ∀ i ≤ k, k.factorial * (n - i) ∣ n.centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro bound witnesses k
  obtain ⟨n, hkn, hd⟩ := witnesses k
  refine ⟨k, le_rfl, n, hkn, ?_⟩
  intro p hp _
  obtain ⟨i, hi, hb⟩ := bound n k p hkn hp
  have hn : k.factorial * (n - i) ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero _) (by omega)
  have hm := (Nat.factorization_le_iff_dvd hn (Nat.centralBinom_ne_zero n)).2 (hd i hi) p
  apply (hb.trans hm).trans_eq
  simpa only [Nat.centralBinom, two_mul, Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc] using
    (Nat.factorization_choose' (n := n) (k := n) hp (Nat.lt_succ_self (Nat.log p (n + n))))

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2
