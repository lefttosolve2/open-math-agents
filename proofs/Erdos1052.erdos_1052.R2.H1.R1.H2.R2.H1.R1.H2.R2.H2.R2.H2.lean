import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R2_H2_R2.H2 := by

  intro n hpos hbal
  have hn0 : n ≠ 0 := hpos.ne'
  constructor
  · have h1 := congrArg (fun m => m.factorization 2) hbal
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply,
      Nat.prime_two.factorization_self, add_comm] at h1
    by_cases h2 : 2 ∈ n.primeFactors
    · rw [← Finset.add_sum_erase _ _ h2] at h1
      have hge1 : 1 ≤ n.factorization 2 :=
        Nat.prime_two.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors h2)
      have h2d : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      have hnd2 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
        obtain ⟨k, hk⟩ := h2d; omega
      have hz : (1 + 2 ^ n.factorization 2).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hnd2
      omega
    · rwa [Finset.erase_eq_of_notMem h2]
  · intro ℓ hℓ hℓ2
    have h1 := congrArg (fun m => m.factorization ℓ) hbal
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne hℓ2, zero_add] at h1
    rw [← h1]
    calc (n.primeFactors.filter (fun p => p ^ n.factorization p % ℓ = ℓ - 1)).card
        = ∑ _p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p % ℓ = ℓ - 1), 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors.filter (fun p => p ^ n.factorization p % ℓ = ℓ - 1),
            (1 + p ^ n.factorization p).factorization ℓ := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hmod : p ^ n.factorization p % ℓ = ℓ - 1 := (Finset.mem_filter.mp hp).2
          have hℓ2le := hℓ.two_le
          have hdvd : ℓ ∣ 1 + p ^ n.factorization p :=
            ⟨p ^ n.factorization p / ℓ + 1, by
              have hdiv := Nat.div_add_mod (p ^ n.factorization p) ℓ
              rw [mul_add, mul_one]; omega⟩
          exact (hℓ.dvd_iff_one_le_factorization (by positivity)).mp hdvd
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization ℓ :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

