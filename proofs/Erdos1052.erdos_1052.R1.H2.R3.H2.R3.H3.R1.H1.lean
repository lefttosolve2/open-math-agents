import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R1
import Mathlib

namespace E1052W47016H1R1

lemma factorization_two_prod_eq_sum {P : Finset ℕ} {e : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, p ≠ 2) :
    (∏ p ∈ P, (1 + p ^ e p)).factorization 2 = P.card := by
  have hne : ∀ p ∈ P, (1 + p ^ e p) ≠ 0 := by
    intro p hp
    have := (hP p hp).two_le
    positivity
  rw [Nat.factorization_prod (fun p hp => hne p hp), Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hodd_p : p % 2 = 1 := by
    have h2 := (hP p hp).two_le
    have hne2 := hodd p hp
    have : p % 2 ≠ 0 := by
      intro h
      apply hne2
      have := Nat.dvd_of_mod_eq_zero h
      exact (hP p hp).eq_of_dvd_of_dvd this (dvd_refl 2) ▸ rfl
    omega
  have hpe_odd : (p ^ e p) % 2 = 1 := by
    induction e p with
    | zero => rfl
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hodd_p]
  have hfac : (1 + p ^ e p).factorization 2 = 1 := by
    have hdvd : 2 ∣ 1 + p ^ e p := by omega
    have hge : 1 ≤ (1 + p ^ e p).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (hne p hp)).mp hdvd
    have hndvd : ¬ 4 ∣ 1 + p ^ e p := by omega
    have hlt : ¬ 2 ≤ (1 + p ^ e p).factorization 2 := by
      intro h2
      exact hndvd ((Nat.prime_two.pow_dvd_iff_le_factorization (hne p hp)).mpr h2)
    omega
  exact hfac

end E1052W47016H1R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R3_H3_R1.H1 := by
  intro n hn
  unfold Erdos1052.IsUnitaryPerfect at hn
  obtain ⟨hpos, hsum⟩ := hn
  have hn0 : n ≠ 0 := by omega
  set P := n.primeFactors.erase 2 with hPdef
  -- n = 2^a * prod of odd prime powers
  have hnfac : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hsplit : n.primeFactors = insert 2 P := by
    by_cases h2 : 2 ∈ n.primeFactors
    · rw [hPdef, Finset.insert_erase h2]
    · rw [hPdef, Finset.erase_eq_of_not_mem h2, Finset.insert_eq_of_mem]
      sorry
  sorry
