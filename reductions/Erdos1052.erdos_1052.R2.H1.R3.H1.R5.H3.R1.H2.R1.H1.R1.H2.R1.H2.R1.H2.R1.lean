import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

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
      let S := ((A.filter (fun a => a.primeFactors.sup id = q)).image (fun a : ℕ => a / q ^ a.factorization q))
      ∀ x ∈ S, (S.filter (fun d => d ∣ x)).card ≤ B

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
      let S := ((A.filter (fun a => a.primeFactors.sup id = q)).image (fun a : ℕ => a / q ^ a.factorization q))
      ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, x ∣ y → x = y) → T.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h k J
  obtain ⟨M, B, h⟩ := h J
  obtain ⟨N, C, k⟩ := k J
  refine ⟨max M N, C * (B + 1), ?_⟩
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
  let S := ((A.filter (fun a => a.primeFactors.sup id = q)).image (fun a : ℕ => a / q ^ a.factorization q))
  let D (x : ℕ) := S.filter (fun d => d ∣ x)
  let rank (x : ℕ) := (D x).card
  have bounded : ∀ x ∈ S, rank x ≤ B :=
    h n hn four E size r hr prime A (sub M (le_max_left ..)) q
  have width := k n hn four E size r hr prime A (sub N (le_max_right ..)) q
  have bound : S.card ≤ C * (range (B + 1)).card := by
    refine card_le_mul_card_image_of_maps_to (f := rank) ?_ C ?_
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (bounded x hx))
    · intro i hi
      apply width _ (filter_subset _ _)
      intro x hx y hy hxy
      obtain ⟨hxS, hxi⟩ := mem_filter.mp hx
      obtain ⟨hyS, hyi⟩ := mem_filter.mp hy
      by_contra hne
      have strict : D x ⊂ D y := by
        apply Finset.ssubset_iff_subset_ne.mpr
        constructor
        · intro z hz
          exact mem_filter.mpr ⟨(mem_filter.mp hz).1, dvd_trans (mem_filter.mp hz).2 hxy⟩
        · intro eq
          have hyy : y ∈ D y := mem_filter.mpr ⟨hyS, dvd_refl _⟩
          rw [← eq] at hyy
          exact hne (Nat.dvd_antisymm hxy (mem_filter.mp hyy).2)
      have lt : rank x < rank y := card_lt_card strict
      omega
  simpa using bound

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
