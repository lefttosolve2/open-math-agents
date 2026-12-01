import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1

open Polynomial Finset

/-- Bound the number of distinct rough exponents represented by a common
recipient set. Each exponent needs only one witness. -/
def H1 : Prop :=
  ∀ J : ℕ, ∃ M D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ E A : Finset ℕ, E.card ≤ J →
    (∀ a ∈ A, (∃ q ∈ a.primeFactors, M + 2 < q) ∧
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = a ∧
        (eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs.primeFactors ⊆
          insert ((2 * a).primeFactors.sup id) E) → A.card ≤ D

/-- Uniform fixed-index multiplicity for rough exponents with completely
prescribed allowable prime support of bounded cardinality. -/
def H2 : Prop :=
  ∀ s : ℕ, ∃ L B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ a : ℕ, (∃ q ∈ a.primeFactors, L + 2 < q) →
    ∀ T W : Finset ℕ, T.card ≤ s →
    (∀ p ∈ W, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = a ∧
      (eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs.primeFactors ⊆ T) →
    W.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1.H2 := by
  intro distinct multiplicity J
  obtain ⟨M, D, hd⟩ := distinct J
  obtain ⟨L, B, hb⟩ := multiplicity (J + 1)
  refine ⟨max M L, D * B, ?_⟩
  intro n hn four E P size src
  let A := P.image (fun p => n.factorization p)
  have support (p) (hp : p ∈ P) :
      (eval (p : ℤ) (cyclotomic (2 * n.factorization p) ℤ)).natAbs.primeFactors ⊆
        insert ((2 * n.factorization p).primeFactors.sup id) E := by
    intro r hr
    rcases (src p hp).2.2.2 r hr with he | ⟨hi, largest⟩
    · exact mem_insert_of_mem he
    · apply mem_insert.mpr
      exact Or.inl (le_antisymm (le_sup (f := id) hi) (Finset.sup_le largest))
  have count : A.card ≤ D := by
    apply hd n hn four E A size
    intro a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    obtain ⟨pn, odd, ⟨q, hq, big⟩, _⟩ := src p hp
    exact ⟨⟨q, hq, by omega⟩, p, pn, odd, rfl, support p hp⟩
  have fiber (a) (ha : a ∈ A) :
      (P.filter (fun p => n.factorization p = a)).card ≤ B := by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp ha
    obtain ⟨q, hq, big⟩ := (src w hw).2.2.1
    apply hb n hn four (n.factorization w) ⟨q, hq, by omega⟩ (insert ((2 * n.factorization w).primeFactors.sup id) E)
    · exact (card_insert_le ..).trans (by omega)
    · intro p hp
      obtain ⟨hm, eq⟩ := mem_filter.mp hp
      exact ⟨(src p hm).1, (src p hm).2.1, eq, eq ▸ support p hm⟩
  calc
    P.card = ∑ a ∈ A, (P.filter (fun p => n.factorization p = a)).card :=
      card_eq_sum_card_fiberwise (fun p hp => mem_image_of_mem _ hp)
    _ ≤ ∑ _a ∈ A, B := sum_le_sum fiber
    _ = A.card * B := by simp
    _ ≤ D * B := Nat.mul_le_mul_right B count

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1
