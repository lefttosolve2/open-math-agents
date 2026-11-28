import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R3.H2.R3.H2

Apply `omitted_product` from `OMA.R_Erdos1052_erdos_1052_R2_H1_R3` to `R \ U` and multiply the
resulting upper bound by `w ≥ 0` using `w * ∏_{R \ U} = 2` (from `balance_weight`).

Credit: @DPS0340
-/

namespace ProofR2H1R3H2R3H2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3.H2 := by
  intro n hn _
  dsimp only
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro U _ hqpr Y hY hge
  have homit : (∏ q ∈ R \ U, (1 + 1 / (q : ℚ) ^ n.factorization q)) ≤ 1 + 3 / (2 * (Y : ℚ) - 3) :=
    OMA.R_Erdos1052_erdos_1052_R2_H1_R3.omitted_product hY fun q hq =>
      ⟨(hqpr q hq).1, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2.1,
        (hqpr q hq).2.2, hge q hq⟩
  have hsub : R \ U ⊆ n.primeFactors := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hsplit : (∏ p ∈ n.primeFactors \ (R \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)) *
      (∏ p ∈ R \ U, (1 + 1 / (p : ℚ) ^ n.factorization p)) = 2 := by
    rw [Finset.prod_sdiff hsub]
    exact OMA.R_Erdos1052_erdos_1052_R2_H1_R3.balance_weight hn
  have hwnn : 0 ≤ ∏ p ∈ n.primeFactors \ (R \ U), (1 + 1 / (p : ℚ) ^ n.factorization p) :=
    Finset.prod_nonneg fun _ _ => by positivity
  refine ⟨homit, ?_⟩
  calc (2 : ℚ) = (∏ p ∈ n.primeFactors \ (R \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)) *
          (∏ q ∈ R \ U, (1 + 1 / (q : ℚ) ^ n.factorization q)) := hsplit.symm
    _ ≤ (∏ p ∈ n.primeFactors \ (R \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)) *
          (1 + 3 / (2 * (Y : ℚ) - 3)) := mul_le_mul_of_nonneg_left homit hwnn

end ProofR2H1R3H2R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3.H2 :=
  ProofR2H1R3H2R3H2.h2
