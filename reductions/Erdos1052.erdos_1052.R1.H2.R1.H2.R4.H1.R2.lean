import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R4.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R4.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4_H1_R2

def H1 : Prop :=
  ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n → ∀ (Q T : Finset ℕ),
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ ¬ q^2 ∣ n) →
    (∀ p ∈ T, p ∈ n.primeFactors ∧ n.factorization p = 1 ∧ ∃ q ∈ Q, q ∣ p+1) →
    T.card ≤ Q.card

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ padicValNat 2 n)
    ((P.filter (fun p => p%12=7)).filter (fun p =>
      ∀ q ∈ Finset.range 128, q.Prime → q ≠ 2 → ¬ q ∣ p+1)).card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4.H1 := by
  classical
  rintro count ⟨A, rough⟩
  refine ⟨128+A, fun n hn ns S spec large prod four three ext => ?_⟩
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ padicValNat 2 n)
  let T := P.filter (fun p => p%12=7)
  let R := T.filter (fun p => ∀ q ∈ Finset.range 128, q.Prime → q ≠ 2 → ¬ q ∣ p+1)
  let Q := (Finset.range 128).filter (fun q => q.Prime ∧ q ≠ 2)
  have hr : R.card ≤ A := rough n hn ns S spec large prod four three ext
  have hc := count n hn Q (T \ R) (by
    intro q hq
    obtain ⟨small, prime, odd⟩ := Finset.mem_filter.mp hq
    refine ⟨prime, odd, fun sq => ?_⟩
    have := (large q ((spec q).mpr ⟨prime, odd, sq⟩)).1
    exact (Nat.not_lt_of_ge this) (Finset.mem_range.mp small)) (by
    intro p hp
    obtain ⟨ht, out⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨mem, _, he, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
    refine ⟨mem, he, ?_⟩
    by_contra! h
    apply out
    exact Finset.mem_filter.mpr ⟨ht, fun q hq prime odd =>
      h q (Finset.mem_filter.mpr ⟨hq, prime, odd⟩)⟩)
  have size : Q.card ≤ 128 := by
    simpa using Finset.card_le_card (Finset.filter_subset (fun q : ℕ => q.Prime ∧ q ≠ 2) (Finset.range 128))
  have partition := Finset.card_sdiff_add_card_eq_card (show R ⊆ T from Finset.filter_subset _ _)
  change T.card ≤ 128+A
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4_H1_R2
