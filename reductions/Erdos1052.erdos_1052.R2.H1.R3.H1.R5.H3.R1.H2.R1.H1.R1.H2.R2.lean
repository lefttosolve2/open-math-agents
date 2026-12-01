import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R2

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
    (A.image (fun a => a.primeFactors.sup id)).card ≤ B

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
    ∀ q : ℕ, (A.filter (fun a => a.primeFactors.sup id = q)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1.H2 := by
  classical
  intro h k J
  obtain ⟨M, B, h⟩ := h J
  obtain ⟨N, C, k⟩ := k J
  refine ⟨max M N, B * C, ?_⟩
  intro n hn four E size r hr prime
  let A := ((r - 1) / 2).divisors.filter (fun a =>
      (∃ q ∈ a.primeFactors, max M N + 2 < q) ∧
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = a ∧
        orderOf (p : ZMod r) = 2 * a ∧
        (eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs.primeFactors ⊆
          insert ((2 * a).primeFactors.sup id) E)
  change A.card ≤ B * C
  have sub (T : ℕ) (ht : T ≤ max M N) : A ⊆ ((r - 1) / 2).divisors.filter (fun a =>
      (∃ q ∈ a.primeFactors, T + 2 < q) ∧
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = a ∧
        orderOf (p : ZMod r) = 2 * a ∧
        (eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs.primeFactors ⊆
          insert ((2 * a).primeFactors.sup id) E) := by
    dsimp only [A]
    intro a ha
    obtain ⟨hd, ⟨q, hq, big⟩, rest⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hd, ⟨q, hq, by omega⟩, rest⟩
  let f (a : ℕ) := a.primeFactors.sup id
  let S := A.image f
  let F (q : ℕ) := A.filter fun a => f a = q
  have cov : A ⊆ S.biUnion F := fun a ha =>
    mem_biUnion.mpr ⟨f a, mem_image_of_mem _ ha, mem_filter.mpr ⟨ha, rfl⟩⟩
  calc
    A.card ≤ (S.biUnion F).card := card_le_card cov
    _ ≤ ∑ q ∈ S, (F q).card := card_biUnion_le
    _ ≤ ∑ _q ∈ S, C := sum_le_sum fun q _ =>
      k n hn four E size r hr prime A (sub N (le_max_right ..)) q
    _ = S.card * C := by simp
    _ ≤ B * C := Nat.mul_le_mul_right C (h n hn four E size r hr prime A (sub M (le_max_left ..)))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R2
