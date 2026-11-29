import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1_H3_R1
import Mathlib
namespace OMAProof81982H2
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1_H3_R1.H2 := by
  intro ε hε
  refine ⟨ε / 2, by positivity, ?_⟩
  intro α B f n hn hB hf hsum
  set Bg := B.filter (fun e => ε / 2 * (n : ℝ) ≤ f e) with hBg
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hsplit : ∑ e ∈ B, (f e : ℝ) = ∑ e ∈ Bg, (f e : ℝ) +
      ∑ e ∈ B.filter (fun e => ¬ (ε / 2 * (n : ℝ) ≤ f e)), (f e : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not B _ _).symm
  have h1 : ∑ e ∈ Bg, (f e : ℝ) ≤ ∑ _e ∈ Bg, (n : ℝ) :=
    Finset.sum_le_sum (fun e he => by exact_mod_cast hf e (Finset.mem_filter.mp he).1)
  have h2 : ∑ e ∈ B.filter (fun e => ¬ (ε / 2 * (n : ℝ) ≤ f e)), (f e : ℝ) ≤
      ∑ _e ∈ B.filter (fun e => ¬ (ε / 2 * (n : ℝ) ≤ f e)), ε / 2 * (n : ℝ) :=
    Finset.sum_le_sum (fun e he => le_of_lt (not_le.mp (Finset.mem_filter.mp he).2))
  rw [Finset.sum_const, nsmul_eq_mul] at h1 h2
  have h3 : ((B.filter (fun e => ¬ (ε / 2 * (n : ℝ) ≤ f e))).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (B.filter (fun e => ¬ (ε / 2 * (n : ℝ) ≤ f e))).card ≤ n ^ 2 :=
      (Finset.card_filter_le _ _).trans hB
    exact_mod_cast this
  have h4 : ((B.filter (fun e => ¬ (ε / 2 * (n : ℝ) ≤ f e))).card : ℝ) * (ε / 2 * n) ≤
      (n : ℝ) ^ 2 * (ε / 2 * n) := mul_le_mul_of_nonneg_right h3 (by positivity)
  have h5 : ε * (n : ℝ) ^ 3 ≤ (Bg.card : ℝ) * n + (n : ℝ) ^ 2 * (ε / 2 * n) := by
    linarith
  have h6 : ε / 2 * (n : ℝ) ^ 2 * n ≤ (Bg.card : ℝ) * n := by nlinarith
  exact le_of_mul_le_mul_right h6 hnr

end OMAProof81982H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1_H3_R1.H2 := OMAProof81982H2.main
