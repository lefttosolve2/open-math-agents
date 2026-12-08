import Research.PrimeDivisorsOfSolutions

/-!
# Two large prime divisors in the A327468 congruence

Fix a base k ≥ 3 and a finite set S of primes. If a solution m has just
one prime q outside S, write m = qᵉu. All prime powers in u are bounded
in terms of S. Reducing modulo q gives q ∣ kᵘ + k − 1, so q is bounded too.
Thus any infinite family of solutions must contain infinitely many members
with at least two distinct primes outside any prescribed finite set.
-/

namespace A327468

private theorem divisor_bound {k m d : ℕ} (hk : 3 ≤ k) (hm : 0 < m)
    (sol : m ∣ k ^ m + k - 1) (hd : d ∣ m) (S : Finset ℕ) (hs : d.primeFactors ⊆ S) :
    d ≤ ∏ p ∈ S, (k - 1) ^ (p - 1) := by
  have hdpos := Nat.pos_of_dvd_of_pos hd hm
  calc
    d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := Nat.prod_primeFactors_pow_factorization hdpos.ne'
    _ ≤ ∏ p ∈ d.primeFactors, (k - 1) ^ (p - 1) := by
      apply Finset.prod_le_prod'
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hpow := prime_power_bound hk hm sol hprime (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))
        ((Nat.ordProj_dvd d p).trans hd)
      have hbase : 1 < (k - 1) ^ (p - 1) :=
        one_lt_pow₀ (by omega) (by have := hprime.two_le; omega)
      exact (Nat.le_of_dvd (by omega) hpow).trans (Nat.sub_le ..)
    _ ≤ ∏ p ∈ S, (k - 1) ^ (p - 1) :=
      Finset.prod_le_prod_of_subset_of_one_le' hs (fun _ _ _ => Nat.one_le_pow _ _ (by omega))

theorem finite_at_most_one_outside {k : ℕ} (hk : 3 ≤ k) (S : Finset ℕ) :
    Set.Finite {m : ℕ | 0 < m ∧ m ∣ k ^ m + k - 1 ∧ (m.primeFactors \ S).card ≤ 1} := by
  let B := ∏ p ∈ S, (k - 1) ^ (p - 1)
  apply (finite_smooth_solutions hk (S ∪ Finset.range (k ^ B + k))).subset
  rintro m ⟨hm, sol, hs⟩
  refine ⟨hm, sol, ?_⟩
  intro q hqm
  by_cases hqS : q ∈ S
  · exact Finset.mem_union_left _ hqS
  apply Finset.mem_union_right
  have hq := Nat.prime_of_mem_primeFactors hqm
  let _ : Fact q.Prime := ⟨hq⟩
  let u := m / q ^ m.factorization q
  have hd : u ∣ m := Nat.ordCompl_dvd m q
  have hsmall : u.primeFactors ⊆ S := by
    intro r hr
    by_contra hrS
    have hrm := Nat.primeFactors_mono hd hm.ne' hr
    have heq : r = q := Finset.card_le_one_iff.mp hs (Finset.mem_sdiff.mpr ⟨hrm, hrS⟩)
      (Finset.mem_sdiff.mpr ⟨hqm, hqS⟩)
    subst r
    exact Nat.not_dvd_ordCompl hq hm.ne' (Nat.dvd_of_mem_primeFactors hr)
  have hu : u ≤ B := divisor_bound hk hm sol hd S hsmall
  have hprod : q ^ (m.factorization q) * u = m := Nat.ordProj_mul_ordCompl_eq_self m q
  have hdiv := (Nat.dvd_of_mem_primeFactors hqm).trans sol
  rw [show k ^ m + k - 1 = k ^ m + (k - 1) by omega, ← ZMod.natCast_eq_zero_iff,
    Nat.cast_add, Nat.cast_pow, ← hprod, pow_mul, ZMod.pow_card_pow] at hdiv
  have hqu : q ∣ k ^ u + (k - 1) := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    simpa only [Nat.cast_add, Nat.cast_pow] using hdiv
  have hle := Nat.le_of_dvd (show 0 < k ^ u + (k - 1) by omega) hqu
  have hmono := Nat.pow_le_pow_right (by omega : 0 < k) hu
  exact Finset.mem_range.mpr (by omega)

theorem infinitely_many_with_two_outside {k : ℕ} (hk : 3 ≤ k) (S : Finset ℕ)
    (h : Set.Infinite {m : ℕ | 0 < m ∧ m ∣ k ^ m + k - 1}) :
    Set.Infinite {m : ℕ | 0 < m ∧ m ∣ k ^ m + k - 1 ∧ 2 ≤ (m.primeFactors \ S).card} := by
  apply (h.sdiff (finite_at_most_one_outside hk S)).mono
  rintro m ⟨⟨hm, sol⟩, hex⟩
  refine ⟨hm, sol, ?_⟩
  by_contra! hf
  exact hex ⟨hm, sol, by omega⟩

#print axioms infinitely_many_with_two_outside

end A327468
