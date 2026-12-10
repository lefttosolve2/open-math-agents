import Mathlib

/-!
# Prime divisors of solutions to the A327468 congruence

OEIS A327468 lists the positive solutions of m ∣ 8^m + 7. Its conjecture
considers m ∣ k^m + k − 1 for each k > 1. For k ≥ 3, every prime power
dividing a solution divides an explicit integer depending only on k and its
prime base. Thus any infinite collection of solutions needs unbounded primes.
-/

namespace A327468

private theorem odd_solution {k m : ℕ} (hk : 1 ≤ k) (hm : 0 < m)
    (h : m ∣ k ^ m + k - 1) : Odd m := by
  by_contra! hme
  have h2 : 2 ∣ k ^ m + k - 1 := (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hme)).trans h
  rcases Nat.even_or_odd k with he | ho
  · have he' : Even (k ^ m) := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans (dvd_pow_self k hm.ne'))
    obtain ⟨a, ha⟩ := he
    obtain ⟨b, hb⟩ := he'
    omega
  · have ho' : Odd (k ^ m) := ho.pow
    obtain ⟨a, ha⟩ := ho
    obtain ⟨b, hb⟩ := ho'
    omega

theorem prime_power_bound {k m p e : ℕ} (hk : 3 ≤ k) (hm : 0 < m)
    (h : m ∣ k ^ m + k - 1) (hp : p.Prime) (he : 0 < e) (hd : p^e ∣ m) :
    p ^ e ∣ (k - 1) ^ (p - 1) - 1 := by
  have hpk : ¬ p ∣ k := by
    intro hpk
    have hpm : p ∣ m := (dvd_pow_self p he.ne').trans hd
    have h1 : p ∣ k ^ m + k - 1 := hpm.trans h
    have h2 : p ∣ k ^ m + k := dvd_add (hpk.trans (dvd_pow_self k hm.ne')) hpk
    have heq : k ^ m + k = (k ^ m + k - 1) + 1 := by omega
    rw [heq] at h2
    exact hp.not_dvd_one ((Nat.dvd_add_right h1).mp h2)
  have hpd : p ∣ m := (dvd_pow_self p he.ne').trans hd
  have hpodd : Odd p := (odd_solution (by omega) hm h).of_dvd_nat hpd
  have hpeven : Even (p - 1) := by
    obtain ⟨a, ha⟩ := hpodd
    exact ⟨a, by omega⟩
  have cop : k.Coprime (p^e) := (hp.coprime_iff_not_dvd.mpr hpk).symm.pow_right e
  have hphi : (p^e).totient ∣ m * (p-1) := by
    rw [Nat.totient_prime_pow hp he]
    exact mul_dvd_mul ((pow_dvd_pow p (Nat.sub_le e 1)).trans hd) (dvd_refl _)
  have hEuler : (k ^ (m * (p-1)) : ℕ) ≡ 1 [MOD p^e] := by
    obtain ⟨t, ht⟩ := hphi
    simpa [ht, pow_mul] using (Nat.ModEq.pow_totient cop).pow t
  have hzero : ((k : ZMod (p^e))^m + (k-1 : ℕ)) = 0 := by
    have hn : k ^ m + (k-1) = k ^ m + k - 1 := by omega
    have hdvd : p^e ∣ k ^ m + (k-1) := hn ▸ (hd.trans h)
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 hdvd
  have hneg : -((k-1 : ℕ) : ZMod (p^e)) = (k : ZMod (p^e))^m := by linear_combination -hzero
  have hunit : (((k-1 : ℕ) : ZMod (p^e)) ^ (p-1)) = 1 := by
    rw [← hpeven.neg_pow, hneg, ← pow_mul, ← Nat.cast_pow]
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hEuler
  apply Nat.modEq_iff_dvd' (by exact Nat.one_le_pow _ _ (by omega) ) |>.mp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa using hunit.symm

theorem smooth_bound {k m : ℕ} (hk : 3 ≤ k) (hm : 0 < m)
    (h : m ∣ k ^ m + k - 1) (S : Finset ℕ) (hs : m.primeFactors ⊆ S) :
    m ≤ ∏ p ∈ S, (k - 1) ^ (p - 1) := by
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := Nat.prod_primeFactors_pow_factorization hm.ne'
    _ ≤ ∏ p ∈ m.primeFactors, (k - 1) ^ (p - 1) := by
      apply Finset.prod_le_prod'
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have he : 0 < m.factorization p := Finsupp.mem_support_iff.mp hp |> Nat.pos_of_ne_zero
      have hdiv := prime_power_bound hk hm h hpr he (Nat.ordProj_dvd m p)
      have hexp : 0 < p - 1 := by have := hpr.two_le; omega
      have hpos : 1 < (k - 1) ^ (p - 1) := one_lt_pow₀ (by omega) hexp.ne'
      exact (Nat.le_of_dvd (by omega) hdiv).trans (Nat.sub_le _ _)
    _ ≤ ∏ p ∈ S, (k - 1) ^ (p - 1) :=
      Finset.prod_le_prod_of_subset_of_one_le' hs (fun _ _ _ => Nat.one_le_pow _ _ (by omega))

theorem finite_smooth_solutions {k : ℕ} (hk : 3 ≤ k) (S : Finset ℕ) :
    Set.Finite {m : ℕ | 0 < m ∧ m ∣ k ^ m + k - 1 ∧ m.primeFactors ⊆ S} := by
  apply (Set.finite_Iic (∏ p ∈ S, (k - 1) ^ (p - 1))).subset
  exact fun _ hm => smooth_bound hk hm.1 hm.2.1 S hm.2.2

#print axioms prime_power_bound
#print axioms finite_smooth_solutions

end A327468
