import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R1

/-! Factor the quotient prime out of a single local divisor sum.
The resulting balance equation involves the complementary product. -/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R1_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ m r k : ℕ, A < padicValNat 2 m → r.Prime → 5 ≤ r →
    m.Coprime r → 2 ∈ m.primeFactors →
    1 + 2 ^ m.factorization 2 = r * k →
    (r + 1) * k * (∏ q ∈ m.primeFactors.erase 2, (1 + q ^ m.factorization q)) = 2 * m →
    r + 1 ≤ 2 * padicValNat 2 m

def H2 : Prop :=
  ∃ A : ℕ, ∀ m r p k : ℕ, A < padicValNat 2 m → r.Prime → 5 ≤ r →
    m.Coprime r → p ∈ m.primeFactors → p ≠ 2 →
    ¬ r ∣ 1 + 2 ^ m.factorization 2 →
    1 + p ^ m.factorization p = r * k →
    (r + 1) * k * (∏ q ∈ m.primeFactors.erase p, (1 + q ^ m.factorization q)) = 2 * m →
    r + 1 ≤ 2 * padicValNat 2 m

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro m s d r ha hd hdiv hr hfive hc
  have hsum : d + s = 2 * m := by dsimp [d] at hd ⊢; omega
  have hrd : r * d = s := Nat.div_mul_cancel hdiv
  have hbal : (r + 1) * d = 2 * m := by rw [add_mul, one_mul, hrd]; omega
  let f := fun p : ℕ => 1 + p ^ m.factorization p
  have split (p : ℕ) (hp : p ∈ m.primeFactors) (k : ℕ) (hk : f p = r * k) :
      (r + 1) * k * ((m.primeFactors.erase p).prod f) = 2 * m := by
    have hprod := Finset.mul_prod_erase m.primeFactors f hp
    change f p * _ = s at hprod
    rw [hk, mul_assoc, ← hrd] at hprod
    have he := Nat.eq_of_mul_eq_mul_left hr.pos hprod
    rwa [mul_assoc, he]
  have htwo : 2 ∈ m.primeFactors := by
    by_contra h
    have hz : m.factorization 2 = 0 := Finsupp.notMem_support_iff.mp h
    rw [Nat.factorization_def m Nat.prime_two] at hz
    omega
  have bound : r + 1 ≤ 2 * padicValNat 2 m := by
    by_cases h : r ∣ f 2
    · obtain ⟨k, hk⟩ := h
      exact hA m r k (lt_of_le_of_lt (le_max_left ..) ha) hr hfive hc htwo hk (split 2 htwo k hk)
    · have hmem : r ∣ m.primeFactors.prod f := ⟨d, hrd.symm⟩
      obtain ⟨p, hp, k, hk⟩ := (hr.prime.dvd_finsetProd_iff f).mp hmem
      have hne : p ≠ 2 := by rintro rfl; exact h ⟨k, hk⟩
      exact hB m r p k (lt_of_le_of_lt (le_max_right ..) ha) hr hfive hc hp hne h hk
        (split p hp k hk)
  have hle := Nat.mul_le_mul_right d bound
  rw [hbal, Nat.mul_assoc] at hle
  omega

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R1_H2_R1
