import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R2
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R13.H3.R2.H2

Olivier's theorem: for a nonnegative antitone summable sequence `f : ℕ → ℝ`, `n * f n → 0`.
-/

namespace OMA.Proof_Erdos142_olivier

open Filter Topology

private lemma main_proof : OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R2.H2 := by
  intro f hf0 hanti hsum
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcauchy : CauchySeq (fun n : ℕ => ∑ k ∈ Finset.range n, f k) :=
    hsum.hasSum.tendsto_sum_nat.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy (ε / 3) (by positivity)
  refine ⟨max (2 * N + 2) 4, fun n hn => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : 2 * N + 2 ≤ n := le_trans (le_max_left _ _) hn
  set m : ℕ := n / 2
  have hm_ge : N ≤ m := by omega
  have hn_ge : N ≤ n := by omega
  have hmn : m ≤ n := by omega
  have hdist : dist (∑ k ∈ Finset.range n, f k) (∑ k ∈ Finset.range m, f k) < ε / 3 :=
    hN n hn_ge m hm_ge
  rw [Real.dist_eq] at hdist ⊢
  have hsub : (∑ k ∈ Finset.range n, f k) - (∑ k ∈ Finset.range m, f k) =
      ∑ k ∈ Finset.Ico m n, f k := by
    have hsplit := Finset.sum_range_add_sum_Ico f hmn
    linarith
  have hico_ge : ((n - m : ℕ) : ℝ) * f n ≤ ∑ k ∈ Finset.Ico m n, f k := by
    calc
      ((n - m : ℕ) : ℝ) * f n = ∑ _k ∈ Finset.Ico m n, f n := by
        simp [Nat.card_Ico]
      _ ≤ ∑ k ∈ Finset.Ico m n, f k :=
        Finset.sum_le_sum fun k hk => hanti (le_of_lt (Finset.mem_Ico.mp hk).2)
  have hico_nn : 0 ≤ ∑ k ∈ Finset.Ico m n, f k :=
    Finset.sum_nonneg fun k _ => hf0 k
  have hico_lt : ∑ k ∈ Finset.Ico m n, f k < ε / 3 := by
    rw [hsub, abs_of_nonneg hico_nn] at hdist
    exact hdist
  have hn_le_3 : (n : ℝ) ≤ 3 * ((n - m : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n ≤ 3 * (n - m))
  have hnf_nn : 0 ≤ (n : ℝ) * f n := mul_nonneg (Nat.cast_nonneg n) (hf0 n)
  rw [sub_zero, abs_of_nonneg hnf_nn]
  calc
    (n : ℝ) * f n ≤ (3 * ((n - m : ℕ) : ℝ)) * f n :=
      mul_le_mul_of_nonneg_right hn_le_3 (hf0 n)
    _ = 3 * (((n - m : ℕ) : ℝ) * f n) := by ring
    _ ≤ 3 * (∑ k ∈ Finset.Ico m n, f k) := by linarith
    _ < 3 * (ε / 3) := by linarith
    _ = ε := by ring

end OMA.Proof_Erdos142_olivier

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R2.H2 :=
  OMA.Proof_Erdos142_olivier.main_proof
