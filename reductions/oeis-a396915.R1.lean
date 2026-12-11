import OMAStatements.S_oeis_a396915

namespace OMA.R_oeis_a396915_R1

open OMA.S_oeis_a396915 Filter
open scoped BigOperators

/-- The even-root branch `s = 22n + 4` of the semiprime construction in OEIS A396915. -/
private def quadratic (n : ℕ) : ℕ := 44 * n ^ 2 + 16 * n + 1

/-- Indices through `N` that survive sieving by primes up to the cube root of `N`. -/
private noncomputable def rough (N : ℕ) : Finset ℕ :=
  open Classical in
  (Finset.Icc 1 N).filter fun n => ∀ p ∈ (quadratic n).primeFactors, N < p ^ 3

/-- The remaining indices with a prime divisor at most the square root of the value. -/
private noncomputable def bad (N : ℕ) : Finset ℕ :=
  open Classical in
  (rough N).filter fun n => ∃ p ∈ (quadratic n).primeFactors, p ^ 2 ≤ quadratic n

private theorem derivative_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    arithDeriv (p * q) = p + q := by
  classical
  have hfac : (p * q).primeFactors = {p, q} := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    simp
  have hp' : (p * q).factorization p = 1 := by
    simp [Nat.factorization_mul hp.ne_zero hq.ne_zero, hp.factorization, hq.factorization, Ne.symm h]
  have hq' : (p * q).factorization q = 1 := by
    simp [Nat.factorization_mul hp.ne_zero hq.ne_zero, hp.factorization, hq.factorization, h]
  have hdp : p * q / p = q := Nat.mul_div_cancel_left q hp.pos
  have hdq : p * q / q = p := Nat.mul_div_cancel p hq.pos
  simp [arithDeriv, hfac, Finset.sum_insert, h, hp', hq', hdp, hdq, Nat.add_comm]

private theorem quadratic_large {n : ℕ} (hn : 1 ≤ n) : 5 < quadratic n := by
  unfold quadratic
  omega

private theorem semiprime_term {n : ℕ} (hn : 1 ≤ n) (hq : (quadratic n).Prime) :
    IsTerm (5 * quadratic n) := by
  have h5 : Nat.Prime 5 := by decide
  have hlarge := quadratic_large hn
  have hne : 5 ≠ quadratic n := hlarge.ne
  refine ⟨by omega, ?_, ?_, ⟨22 * n + 4, ?_⟩⟩
  · simp [Nat.prime_mul_iff, hq.ne_one]
  · exact (Nat.squarefree_mul ((Nat.coprime_primes h5 hq).mpr hne)).mpr
      ⟨h5.squarefree, hq.squarefree⟩
  · rw [derivative_mul_primes h5 hq hne]
    unfold quadratic
    ring

private theorem prime_of_surviving {N n : ℕ} (hn : n ∈ rough N \ bad N) :
    1 ≤ n ∧ (quadratic n).Prime := by
  classical
  obtain ⟨hr, hb⟩ := Finset.mem_sdiff.mp hn
  have hn' : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
  refine ⟨hn', ?_⟩
  by_contra hp
  have hq : 5 < quadratic n := quadratic_large hn'
  have hpos : 0 < quadratic n := by omega
  have hne : quadratic n ≠ 1 := by omega
  apply hb
  exact Finset.mem_filter.mpr ⟨hr, (quadratic n).minFac,
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne, Nat.minFac_dvd _, hpos.ne'⟩,
    Nat.minFac_sq_le_self hpos hp⟩

/-- A lower-bound sieve at the cube-root cutoff gives an unbounded supply of indices. -/
def H1 : Prop := Tendsto (fun N => (rough N).card) atTop atTop

/-- An eventual bound on the ratio of composite survivors to the other survivors. -/
def H2 : Prop := ∃ C : ℕ, ∀ᶠ N in atTop,
  (bad N).card ≤ C * ((rough N) \ (bad N)).card

/-- Separate the lower-bound sieve from the estimate needed to remove composite values. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396915.main := by
  classical
  intro hrough hbad
  obtain ⟨C, hC⟩ := hbad
  apply Set.infinite_of_forall_exists_gt
  intro K
  obtain ⟨N, hN, hCN⟩ :=
    ((tendsto_atTop.mp hrough ((C + 1) * (K + 2))).and hC).exists
  let good := rough N \ bad N
  have hsub : bad N ⊆ rough N := Finset.filter_subset _ _
  have hcount : (rough N).card ≤ (C + 1) * good.card := calc
    (rough N).card = good.card + (bad N).card := (Finset.card_sdiff_add_card_eq_card hsub).symm
    _ ≤ good.card + C * good.card := Nat.add_le_add_left hCN _
    _ = (C + 1) * good.card := by ring
  have hlarge : K + 1 < good.card := by
    by_contra! hle
    have hbound := hN.trans (hcount.trans (Nat.mul_le_mul_left (C + 1) hle))
    have hstrict := Nat.mul_lt_mul_of_pos_left (by omega : K + 1 < K + 2) (by omega : 0 < C + 1)
    exact (not_le_of_gt hstrict) hbound
  have hw : ∃ n ∈ good, K < n := by
    by_contra! h
    have hsubset : good ⊆ Finset.range (K + 1) := fun n hn =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (h n hn))
    exact (not_le_of_gt hlarge) ((Finset.card_le_card hsubset).trans_eq (Finset.card_range _))
  obtain ⟨n, hn, hKn⟩ := hw
  obtain ⟨hn', hprime⟩ := prime_of_surviving hn
  refine ⟨5 * quadratic n, semiprime_term hn' hprime, ?_⟩
  unfold quadratic
  omega

end OMA.R_oeis_a396915_R1
