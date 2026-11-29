import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Finset Polynomial

def H1 : Prop :=
  ∀ J : ℕ, ∃ M B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ E : Finset ℕ, E.card ≤ J → ∀ r ∈ E, r.Prime →
    ∀ A : Finset ℕ, A ⊆ ((r - 1) / 2).divisors.filter (fun a =>
      (∃ q ∈ a.primeFactors, M + 2 < q) ∧
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = a ∧
        orderOf (p : ZMod r) = 2 * a ∧
        (eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs.primeFactors ⊆
          insert ((2 * a).primeFactors.sup id) E) →
    ∀ q : ℕ,
      ((A.filter (fun a => a.primeFactors.sup id = q)).image (fun a : ℕ => q ^ a.factorization q)).card ≤ B

def H2 : Prop :=
  ∀ J : ℕ, ∃ M B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ E : Finset ℕ, E.card ≤ J → ∀ r ∈ E, r.Prime →
    ∀ A : Finset ℕ, A ⊆ ((r - 1) / 2).divisors.filter (fun a =>
      (∃ q ∈ a.primeFactors, M + 2 < q) ∧
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = a ∧
        orderOf (p : ZMod r) = 2 * a ∧
        (eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs.primeFactors ⊆
          insert ((2 * a).primeFactors.sup id) E) →
    ∀ q : ℕ,
      ((A.filter (fun a => a.primeFactors.sup id = q)).image (fun a : ℕ => a / q ^ a.factorization q)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro h k J
  obtain ⟨M, B, h⟩ := h J
  obtain ⟨N, C, k⟩ := k J
  refine ⟨max M N, B * C, ?_⟩
  intro n hn four E size r hr prime A hA q
  have sub (T : ℕ) (ht : T ≤ max M N) : A ⊆ ((r - 1) / 2).divisors.filter (fun a =>
      (∃ q ∈ a.primeFactors, T + 2 < q) ∧
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = a ∧
        orderOf (p : ZMod r) = 2 * a ∧
        (eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs.primeFactors ⊆
          insert ((2 * a).primeFactors.sup id) E) := by
    intro a ha
    obtain ⟨hd, ⟨q, hq, big⟩, rest⟩ := mem_filter.mp (hA ha)
    exact mem_filter.mpr ⟨hd, ⟨q, hq, by omega⟩, rest⟩
  let S := A.filter (fun a => a.primeFactors.sup id = q)
  let u (a : ℕ) := q ^ a.factorization q
  let v (a : ℕ) := a / u a
  let P := (S.image u).product (S.image v)
  have cover : S ⊆ P.image (fun t => t.1 * t.2) := by
    intro a ha
    exact mem_image.mpr ⟨(u a, v a), mem_product.mpr
      ⟨mem_image_of_mem _ ha, mem_image_of_mem _ ha⟩, Nat.ordProj_mul_ordCompl_eq_self a q⟩
  calc
    S.card ≤ (P.image (fun t => t.1 * t.2)).card := card_le_card cover
    _ ≤ P.card := card_image_le
    _ = (S.image u).card * (S.image v).card := card_product _ _
    _ ≤ B * C := Nat.mul_le_mul
      (h n hn four E size r hr prime A (sub M (le_max_left ..)) q)
      (k n hn four E size r hr prime A (sub N (le_max_right ..)) q)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
