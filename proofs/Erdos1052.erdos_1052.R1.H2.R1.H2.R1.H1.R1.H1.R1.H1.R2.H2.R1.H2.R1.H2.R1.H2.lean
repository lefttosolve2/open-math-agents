import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2: unique supplier.
-- Credit: @sarrazola
-- If an odd prime r divides n exactly once and r divides 1+s for a simple prime s of n,
-- then r divides no other factor 1+b^e of the unitary divisor sum: otherwise r^2 would
-- divide the product of the two factors, which divides 2n.

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro n r s hn hr r2 hrv hs hsv hrs b hb hbs hdiv
  have prod := prod_eq_two_mul hn
  have sub : ({s, b} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset hs (Finset.singleton_subset_iff.mpr hb)
  have pair := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) sub
  rw [prod, Finset.prod_insert (by simpa using hbs.symm), Finset.prod_singleton, hsv, pow_one] at pair
  have hrs' : r ∣ 1 + s := by rwa [Nat.add_comm] at hrs
  have sq : r ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul hrs' hdiv).trans pair
  have cop : Nat.Coprime (r ^ 2) 2 :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hr Nat.prime_two).mpr r2)
  have sqn : r ^ 2 ∣ n := cop.dvd_of_dvd_mul_left sq
  have le := (hr.pow_dvd_iff_le_factorization hn.2.ne').mp sqn
  omega
