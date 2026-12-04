import OMAStatements.S_oeis_a188145

namespace OMA.X_oeis_a188145

open OMA.S_oeis_a188145

theorem derivative_prime_product (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    {n : ℕ} (hn : (∏ p ∈ s, p) = n) :
    arithDeriv n = ∑ p ∈ s, n / p := by
  have hFactors : n.primeFactors = s := hn ▸ Nat.primeFactors_prod hs
  unfold arithDeriv
  rw [hFactors]
  apply Finset.sum_congr rfl
  intro p hp
  have hCount : n.factorization p = 1 := by
    rw [← hn, Nat.factorization_prod_apply (fun q hq => (hs q hq).ne_zero)]
    rw [Finset.sum_eq_single p]
    · exact (hs p hp).factorization_self
    · intro q hq hne
      rw [(hs q hq).factorization, Finsupp.single_eq_of_ne hne.symm]
    · exact fun h => (h hp).elim
  rw [hCount, one_mul]

theorem first_derivative : arithDeriv 4748929206 = 4769647901 := by
  rw [derivative_prime_product {2, 3, 7, 37, 1669, 1831} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num) (by decide)]
  decide

theorem second_derivative : arithDeriv 4769647901 = 20718695 := by
  rw [derivative_prime_product {347, 709, 19387} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num) (by decide)]
  decide

end OMA.X_oeis_a188145

open OMA.X_oeis_a188145

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a188145.main) := by
  intro h
  have hm := (h 4748929206 (by norm_num)).mp (by
    rw [first_derivative, second_derivative])
  have hPrime := hm.2
  rw [first_derivative] at hPrime
  have hDiv : 347 ∣ 4769647901 := by norm_num
  have hEq := (hPrime.dvd_iff_eq (a := 347) (by norm_num)).mp hDiv
  norm_num at hEq
