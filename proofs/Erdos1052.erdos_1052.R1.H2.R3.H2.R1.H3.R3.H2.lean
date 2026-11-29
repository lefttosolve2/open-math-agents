import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R3

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R3
-- Credit: @trnorga

namespace OMA.Step6

/-- A product of `S.card` even natural numbers is divisible by `2 ^ S.card`. -/
lemma two_pow_card_dvd_prod {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (h : ∀ x ∈ S, 2 ∣ f x) : 2 ^ S.card ∣ ∏ x ∈ S, f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_dvd_mul (h a (Finset.mem_insert_self a s))
        (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

end OMA.Step6

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R3.H2 := by
  intro n hn hprod
  classical
  have hsub : n.primeFactors.erase 2 ⊆ n.primeFactors := Finset.erase_subset _ _
  have heven : ∀ p ∈ n.primeFactors.erase 2, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors (hsub hp)
    have hne2 : p ≠ 2 := Finset.ne_of_mem_erase hp
    have hodd : Odd p := hpprime.odd_of_ne_two hne2
    have hsum : Even (1 + p ^ n.factorization p) := Odd.add_odd odd_one hodd.pow
    exact hsum.two_dvd
  have h1 : 2 ^ (n.primeFactors.erase 2).card ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) :=
    OMA.Step6.two_pow_card_dvd_prod _ _ heven
  have h2 : (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) ∣
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have h3 : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← hprod]
    exact dvd_trans h1 h2
  have hk :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity : 2 * n ≠ 0)).mp h3
  rw [Nat.factorization_mul (by norm_num) hn.ne'] at hk
  simp only [Nat.Prime.factorization_self Nat.prime_two, Finsupp.add_apply] at hk
  omega
