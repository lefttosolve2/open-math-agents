import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R3.H3.R3.H2
-- Credit: @tsik2011-dev

/-!
Unconditional squarefree Fermat-seed prime embedding `F ⊆ P`, disjointness from `S`,
and exact prime-product identity `∏ p ∈ F, p = 2 ^ padicValNat 2 n + 1`.
-/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R3.H2 := by
  intro n S P F hdisj hsq hsimp hsub
  have hFP : F ⊆ P := by
    intro p hpF
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp (hsub hpF)
    have hpP := Nat.prime_of_mem_primeFactors hpF
    have hpdvd := Nat.dvd_of_mem_primeFactors hpF
    exact Finset.mem_filter.mpr ⟨hpf, hp2, hsimp p hpP hpdvd⟩
  have hSF : Disjoint S F := hdisj.mono_right hFP
  refine ⟨hFP, hSF, ?_⟩
  set m := 2 ^ padicValNat 2 n + 1
  have hm0 : m ≠ 0 := by positivity
  have hsq_prime : ∀ p : ℕ, p.Prime → ¬ p * p ∣ m :=
    Nat.squarefree_iff_prime_squarefree.mp hsq
  have hprod : ∏ p ∈ F, p = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpP := Nat.prime_of_mem_primeFactors hp
    have h1 : 1 ≤ m.factorization p :=
      (hpP.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hp)
    have hnot2 : ¬ 2 ≤ m.factorization p := by
      intro h2
      have hsq_dvd : p * p ∣ m := by
        rw [← pow_two]
        exact (hpP.pow_dvd_iff_le_factorization hm0).mpr h2
      exact hsq_prime p hpP hsq_dvd
    have hfac1 : m.factorization p = 1 := by omega
    rw [hfac1, pow_one]
  exact hprod.trans (prod_primeFactors_pow_self hm0)
