import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R2_H2_R1.H1 := by
  intro α n S w hα hn hS hw hsum
  set T := S.filter (fun x => (α / 2) * (n : ℝ) ≤ (w x : ℝ)) with hT
  set F := S.filter (fun x => ¬ ((α / 2) * (n : ℝ) ≤ (w x : ℝ))) with hF
  have hsplit : ∑ x ∈ T, (w x : ℝ) + ∑ x ∈ F, (w x : ℝ) = ∑ x ∈ S, (w x : ℝ) :=
    Finset.sum_filter_add_sum_filter_not S _ _
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∑ x ∈ T, (w x : ℝ) ≤ T.card * (n : ℝ) := by
    have := Finset.sum_le_card_nsmul T (fun x => (w x : ℝ)) (n : ℝ)
      (fun x hx => by exact_mod_cast hw x (Finset.mem_filter.1 hx).1)
    simpa [nsmul_eq_mul] using this
  have h2 : ∑ x ∈ F, (w x : ℝ) ≤ F.card * ((α / 2) * (n : ℝ)) := by
    have := Finset.sum_le_card_nsmul F (fun x => (w x : ℝ)) ((α / 2) * (n : ℝ))
      (fun x hx => le_of_lt (not_le.1 (Finset.mem_filter.1 hx).2))
    simpa [nsmul_eq_mul] using this
  have hFc : (F.card : ℝ) ≤ (n : ℝ) ^ 2 :=
    le_trans (by exact_mod_cast Finset.card_filter_le S _) hS
  have h3 : (F.card : ℝ) * ((α / 2) * (n : ℝ)) ≤ (n : ℝ) ^ 2 * ((α / 2) * (n : ℝ)) :=
    mul_le_mul_of_nonneg_right hFc (by positivity)
  have key : ((α / 2) * (n : ℝ) ^ 2) * n ≤ (T.card : ℝ) * n := by nlinarith
  exact le_of_mul_le_mul_right key hnpos
