import OMAStatements.S_oeis_a129150

-- First proof in PR 37238. This version uses David Radcliffe's identity
-- D(4m) = 4(m + D(m)) from the OEIS entry.
open OMA.S_oeis_a129150 Finset

private lemma scale (m : ℕ) (hm : 1 < m) :
    arithDeriv (4 * m) = 4 * (m + arithDeriv m) := by
  have h0 : m ≠ 0 := by omega
  have h4 : (4 : ℕ).primeFactors = {2} := by decide +kernel
  have f4 : (4 : ℕ).factorization 2 = 2 := by decide +kernel
  unfold arithDeriv
  rw [Nat.primeFactors_mul (by decide) h0, Nat.factorization_mul (by decide) h0]
  simp only [Finsupp.add_apply, mul_add, sum_add_distrib]
  have two : ∑ p ∈ (4 : ℕ).primeFactors ∪ m.primeFactors, 4 * m / p * (4 : ℕ).factorization p =
      4 * m / 2 * 2 := by
    rw [h4, sum_eq_single_of_mem 2 (by simp), f4]
    intro p _ hp
    have h : p ∉ (4 : ℕ).factorization.support := by
      rw [Nat.support_factorization, h4]
      simpa using hp
    rw [Finsupp.notMem_support_iff.mp h, mul_zero]
  rw [two, mul_sum]
  congr 1
  · omega
  · symm
    have sub : m.primeFactors ⊆ (4 : ℕ).primeFactors ∪ m.primeFactors := subset_union_right
    refine Eq.trans ?_ (sum_subset sub ?_)
    · exact sum_congr rfl fun p hp => by
        rw [← Nat.mul_assoc, Nat.mul_div_assoc _ (Nat.dvd_of_mem_primeFactors hp)]
    · intro p _ hp
      rw [← Nat.support_factorization] at hp
      rw [Finsupp.notMem_support_iff.mp hp, mul_zero]

private lemma grow (m : ℕ) (hm : 1 < m) : 0 < arithDeriv m := by
  have hp := Nat.minFac_prime hm.ne'
  have hd := Nat.minFac_dvd m
  have h0 : m ≠ 0 := by omega
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨m.minFac, Nat.mem_primeFactors.mpr ⟨hp, hd, h0⟩,
    Nat.mul_pos (Nat.div_pos (Nat.minFac_le (by omega)) hp.pos)
      (hp.factorization_pos_of_dvd h0 hd)⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a129150.main := by
  have form (n : ℕ) : ∃ m : ℕ, 1 < m ∧ a n = 4 * m := by
    induction n with
    | zero => exact ⟨2, by decide, rfl⟩
    | succ n ih =>
      obtain ⟨m, hm, e⟩ := ih
      exact ⟨m + arithDeriv m, by omega, by rw [a, e, scale m hm]⟩
  intro n
  obtain ⟨m, hm, e⟩ := form n
  change a n < arithDeriv (a n)
  rw [e, scale m hm]
  have := grow m hm
  omega
