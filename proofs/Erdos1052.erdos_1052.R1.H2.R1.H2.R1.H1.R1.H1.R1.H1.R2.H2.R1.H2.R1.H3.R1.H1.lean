import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H2.R1.H3.R1
-- Credit: @diesimones
-- H1 := ∀ n r : ℕ, Erdos1052.IsUnitaryPerfect n → r.Prime → r ≠ 2 → n.factorization r ≤ 1 →     ∀ b ∈ n.primeFactors, ∀ c ∈ n.primeFactors, b ≠ c →       r ∣ 1 + b ^ n.factorization b → ¬ r ∣ 1 + c ^ n.factorization c

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H3_R1.H1 := by
  intro n r hn hr hr2 hfr b hb c hc hbc h1 h2
  have hpos : 0 < n := hn.2
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hsub : ({b, c} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hpair : (1 + b ^ n.factorization b) * (1 + c ^ n.factorization c) ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_pair (f := fun p => 1 + p ^ n.factorization p) hbc]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hr2d : r ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (mul_dvd_mul h1 h2).trans hpair
  have hcop : Nat.Coprime (r ^ 2) 2 :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hr Nat.prime_two).mpr hr2)
  have h3 : r ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hr2d
  have h4 := (hr.pow_dvd_iff_le_factorization hpos.ne').mp h3
  omega

