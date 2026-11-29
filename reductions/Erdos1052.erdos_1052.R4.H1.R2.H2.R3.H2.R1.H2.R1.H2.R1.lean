import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H2_R1_H2_R1

/-- Primitive divisors at index twice the exponent, outside the small exceptions. -/
def H1 : Prop :=
  ∀ q e : ℕ, q.Prime → 3 < e →
    ∃ r : ℕ, r.Prime ∧ r ∣ 1 + q^e ∧ 2*e ∣ r-1

/-- Component divisibility and odd-prime valuation lifting for a unitary perfect number. -/
def H2 : Prop :=
  ∀ n q p : ℕ, Erdos1052.IsUnitaryPerfect n → q ∈ n.primeFactors →
    p.Prime → 3 < p → p ∣ n.factorization q → p ∣ 1 + q^n.factorization q →
    p^2 ∣ n ∧ ∀ r : ℕ, r.Prime → 2 < r → r ∣ 1 + q^n.factorization q → r ∣ n

/-- Dyadic bands of repeated prime factors dividing a shifted prime factor. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors.filter (fun p => p^2 ∣ n ∧
      ∃ r ∈ n.primeFactors, p ∣ r-1)).image Nat.log2).card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H2_R1.H2 := by
  rintro primitive lift ⟨B, bound⟩
  refine ⟨4+B, fun n hn => ?_⟩
  classical
  let S := n.primeFactors
  let T := S.filter (fun p => p^2 ∣ n ∧ ∃ r ∈ S, p ∣ r-1)
  have sub : S.filter (fun p => ∃ q ∈ S, p ∣ n.factorization q ∧
      p ∣ 1 + q^n.factorization q) ⊆ Finset.range 4 ∪ T := by
    intro p hp
    obtain ⟨pm,q,qm,pe,pc⟩ := Finset.mem_filter.mp hp
    by_cases small : p < 4
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr small)
    have big : 3 < p := by omega
    have eqpos : 0 < n.factorization q := Nat.pos_of_ne_zero
      (Finsupp.mem_support_iff.mp qm)
    have ebig := big.trans_le (Nat.le_of_dvd eqpos pe)
    obtain ⟨r,hr,rc,order⟩ := primitive q _ (Nat.mem_primeFactors.mp qm).1 ebig
    have rbig : 2 < r := by
      have := Nat.le_of_dvd (show 0 < r-1 by have := hr.two_le; omega) order
      omega
    obtain ⟨sq, divides⟩ := lift n q p hn qm (Nat.mem_primeFactors.mp pm).1 big pe pc
    apply Finset.mem_union_right
    exact Finset.mem_filter.mpr ⟨pm,sq,r,Nat.mem_primeFactors.mpr
      ⟨hr, divides r hr rbig rc, (Nat.mem_primeFactors.mp pm).2.2⟩,
      pe.trans ((dvd_mul_left _ _).trans order)⟩
  have h := Finset.card_le_card (Finset.image_subset_image (f := Nat.log2) sub)
  rw [Finset.image_union] at h
  exact h.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    (Finset.card_image_le.trans_eq (Finset.card_range 4)) (bound n hn)))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R1_H2_R1_H2_R1
