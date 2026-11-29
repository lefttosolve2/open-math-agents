import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1 (prod_primeFactors_pow_self prod_eq_two_mul)

/-- Every nonempty set of odd prime components has an incoming edge. Otherwise its
component product divides the product of its own sums, and coprimality also permits
extracting a factor of two for each component. The resulting divisor is too large. -/
private lemma incoming {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {T : Finset ℕ} (hT : T ⊆ n.primeFactors) (hodd : ∀ q ∈ T, q ≠ 2)
    (hne : T.Nonempty) :
    ∃ q ∈ T, ∃ p ∈ n.primeFactors \ T, q ∣ 1 + p ^ n.factorization p := by
  classical
  by_contra! h
  let x := fun p : ℕ => p ^ n.factorization p
  let f := fun p => 1 + x p
  let A := ∏ p ∈ T, x p
  let P := ∏ p ∈ T, f p
  let U := n.primeFactors \ T
  have hA : A ∣ n := by
    rw [← prod_primeFactors_pow_self hn.2.ne']
    exact Finset.prod_dvd_prod_of_subset T n.primeFactors x hT
  have hbalance : (∏ p ∈ U, f p) * P = 2 * n := by
    rw [Finset.prod_sdiff hT]
    exact prod_eq_two_mul hn
  have hcoprime : Nat.Coprime A (∏ p ∈ U, f p) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact (Nat.prime_of_mem_primeFactors (hT hq)).coprime_iff_not_dvd.mpr (h q hq p hp)
  have hAP : A ∣ P :=
    hcoprime.dvd_of_dvd_mul_left (by rw [hbalance]; exact hA.trans (dvd_mul_left n 2))
  have htwo : 2 ^ T.card ∣ P := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd _ _
    intro q hq
    obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors (hT hq)).odd_of_ne_two
      (hodd q hq)).pow (n := n.factorization q)
    exact ⟨k + 1, by dsimp [f, x]; omega⟩
  have hcoprimeTwo : Nat.Coprime (2 ^ T.card) A := by
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact ((Nat.coprime_primes Nat.prime_two (Nat.prime_of_mem_primeFactors (hT hq))).mpr
      (hodd q hq).symm).pow_right (n.factorization q)
  have hlarge : 2 ^ T.card * A ∣ P := hcoprimeTwo.mul_dvd_of_dvd_of_dvd htwo hAP
  have hpos : 0 < P := Finset.prod_pos (fun q _ => by dsimp [f]; omega)
  have hlt : P < 2 ^ T.card * A := by
    have hpoint : ∀ q ∈ T, f q < 2 * x q := by
      intro q hq
      have hprime := Nat.prime_of_mem_primeFactors (hT hq)
      have hexp : n.factorization q ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hT hq
      have hx : 1 < x q := one_lt_pow₀ hprime.one_lt hexp
      dsimp [f]
      omega
    dsimp [P, A]
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    obtain ⟨q, hq⟩ := hne
    exact Finset.prod_lt_prod (fun p _ => by dsimp [f]; omega)
      (fun p hp => (hpoint p hp).le) ⟨q, hq, hpoint q hq⟩
  exact (not_lt_of_ge (Nat.le_of_dvd hpos hlarge)) hlt

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H2_R1_H2_R1.H3 := by
  classical
  intro n hn S htwo hclosed p hp
  by_contra hmissing
  let T := n.primeFactors \ S
  have hT : T ⊆ n.primeFactors := Finset.sdiff_subset
  have hodd (q : ℕ) (hq : q ∈ T) : q ≠ 2 := by
    rintro rfl
    exact (Finset.mem_sdiff.mp hq).2 htwo
  obtain ⟨q, hq, r, hr, hd⟩ := incoming hn hT hodd ⟨p, Finset.mem_sdiff.mpr ⟨hp, hmissing⟩⟩
  have hrS : r ∈ S := by
    by_contra hrS
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hr).1, hrS⟩)
  exact (Finset.mem_sdiff.mp hq).2 (hclosed r hrS (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors (hT hq), hd, by omega⟩))
