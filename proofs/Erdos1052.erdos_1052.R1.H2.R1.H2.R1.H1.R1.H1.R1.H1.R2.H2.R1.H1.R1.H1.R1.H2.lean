import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1.R1.H2: unique source.
-- Credit: @sarrazola
-- If an odd prime r divides n at most once and divides two different factors 1+b^e and 1+c^f
-- of the unitary divisor sum, then r^2 divides their product, which divides 2n, so r^2
-- divides n.

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro n r hn hr r2 hrv b hb c hc hbc hdb hdc
  have prod := prod_eq_two_mul hn
  have sub : ({b, c} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc)
  have pair := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) sub
  rw [prod, Finset.prod_insert (by simpa using hbc), Finset.prod_singleton] at pair
  have sq : r ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul hdb hdc).trans pair
  have cop : Nat.Coprime (r ^ 2) 2 :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hr Nat.prime_two).mpr r2)
  have sqn : r ^ 2 ∣ n := cop.dvd_of_dvd_mul_left sq
  have le := (hr.pow_dvd_iff_le_factorization hn.2.ne').mp sqn
  omega
