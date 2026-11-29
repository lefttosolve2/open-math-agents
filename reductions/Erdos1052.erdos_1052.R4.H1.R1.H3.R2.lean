import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1

-- Reduction Erdos1052.erdos_1052.R4.H1.R1.H3.R2 of step Erdos1052.erdos_1052.R4.H1.R1.H3
-- Credit: @tsik2011-dev

/-!
# Donor-fiber partitioning and local congruence/exponent-parity extraction for Erdos1052 R4.H1.R1.H3

Splits `OMA.R_Erdos1052_erdos_1052_R4_H1_R1.H3` by partitioning simple odd prime targets `p`
over their feeding repeated odd prime-power donors `q ^ e ∥ n` (`e ≥ 2`), while extracting:
1. uniqueness of the donor `q` and squarefreeness of `v_p(1 + q^e) = 1` (`¬ p^2 ∣ 1 + q^e`), and
2. the even/odd exponent local structure (`p ≡ 1 (mod 4)` and `1 + q^e ≡ 2 (mod 4)` when `e` is
   even, vs `e ≥ 3` and `(1 + q) ∣ (1 + q^e)` when `e` is odd).
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2

open scoped BigOperators

private lemma card_le_sum_fibers {S R : Finset ℕ} {F : ℕ → Finset ℕ}
    (hcov : ∀ p ∈ S, ∃ q ∈ R, p ∈ F q) :
    S.card ≤ ∑ q ∈ R, (F q).card :=
  (Finset.card_le_card fun p hp => Finset.mem_biUnion.mpr (hcov p hp)).trans
    Finset.card_biUnion_le

/-- Local donor uniqueness, non-divisibility by `p^2`, and exponent-parity structure (`H1`). -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 →
      ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q → p ∣ 1 + q ^ n.factorization q →
        (∀ q' ∈ n.primeFactors, p ∣ 1 + q' ^ n.factorization q' → q' = q) ∧
        ¬ p ^ 2 ∣ 1 + q ^ n.factorization q ∧
        ((Even (n.factorization q) ∧ p % 4 = 1 ∧ (1 + q ^ n.factorization q) % 4 = 2) ∨
         (Odd (n.factorization q) ∧ 3 ≤ n.factorization q ∧ 1 + q ∣ 1 + q ^ n.factorization q))

/-- Uniform bound on the sum over repeated odd donors `q` of refined target-fiber sizes (`H2`). -/
def H2 : Prop :=
  ∃ B₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    ∑ q ∈ n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q),
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧
        p ∣ 1 + q ^ n.factorization q ∧ ¬ p ^ 2 ∣ 1 + q ^ n.factorization q ∧
        ((Even (n.factorization q) ∧ p % 4 = 1 ∧ (1 + q ^ n.factorization q) % 4 = 2) ∨
         (Odd (n.factorization q) ∧ 3 ≤ n.factorization q ∧ 1 + q ∣ 1 + q ^ n.factorization q)))).card ≤ B₃

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1.H3 := by
  intro h1 h2
  obtain ⟨B₃, hB₃⟩ := h2
  refine ⟨B₃, fun n hn hv2 => ?_⟩
  refine (card_le_sum_fibers ?_).trans (hB₃ n hn hv2)
  intro p hp
  obtain ⟨hpm, hp2, hp1, q, hqm, hq2, hqe, _, hpdvd⟩ := Finset.mem_filter.mp hp
  obtain ⟨_, hnsq, hdich⟩ := h1 n hn hv2 p hpm hp2 hp1 q hqm hq2 hqe hpdvd
  exact ⟨q, Finset.mem_filter.mpr ⟨hqm, hq2, hqe⟩,
    Finset.mem_filter.mpr ⟨hpm, hp2, hp1, hpdvd, hnsq, hdich⟩⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2
