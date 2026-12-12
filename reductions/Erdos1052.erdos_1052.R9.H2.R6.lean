import OMAReductions.R_Erdos1052_erdos_1052_R9

namespace OMA.R_Erdos1052_erdos_1052_R9_H2_R6

-- Removing a simple prime leaves a deficient cofactor. Its deficit
-- recovers the removed prime and divides twice the cofactor.
def H1 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors →
    n.factorization p = 1 →
    ∃ m D : ℕ, n = p * m ∧ p.Coprime m ∧ 0 < D ∧
      D + (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) = 2 * m ∧
      (p + 1) * D = 2 * m

-- For a deficient cofactor m, test the single candidate 2m/D - 1.
-- Only cofactors whose candidate is a small coprime odd prime are relevant.
def H2 : Prop :=
  ∃ A : ℕ, ∀ m D : ℕ, 0 < D →
    D + (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) = 2 * m →
    D ∣ 2 * m →
    let p := 2 * m / D - 1
    p.Prime → p ≠ 2 → p.Coprime m → p ≤ 4 * padicValNat 2 m →
    padicValNat 2 m ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R9.H2 := by
  intro hremove hbound
  obtain ⟨A, hA⟩ := hbound
  refine ⟨A, ?_⟩
  intro n hn _ _ _ hp
  obtain ⟨p, hp, hodd, he, hsmall⟩ := hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨m, D, hmul, hcop, hD, hsum, hprod⟩ := hremove n p hn hp he
  have hm : m ≠ 0 := by
    intro hz
    have := hn.2
    simp [hmul, hz] at this
  have hv : padicValNat 2 n = padicValNat 2 m := by
    rw [hmul, padicValNat.mul hprime.ne_zero hm]
    have hnd : ¬ 2 ∣ p := fun h => hodd ((Nat.dvd_prime hprime).mp h |>.resolve_left (by decide)).symm
    simp [padicValNat.eq_zero_of_not_dvd hnd]
  rw [hv] at hsmall ⊢
  have hdvd : D ∣ 2 * m := ⟨p + 1, by rw [← hprod, Nat.mul_comm]⟩
  have heq : 2 * m / D - 1 = p := by
    rw [← hprod, Nat.mul_div_cancel _ hD]
    omega
  have h := hA m D hD hsum hdvd
  dsimp only at h
  rw [heq] at h
  exact h hprime hodd hcop hsmall

end OMA.R_Erdos1052_erdos_1052_R9_H2_R6
