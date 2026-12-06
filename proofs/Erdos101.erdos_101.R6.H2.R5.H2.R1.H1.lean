import OMAReductions.R_Erdos101_erdos_101_R6_H2_R5_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R5_H2_R1.H1 := by
  intro α n S w hα hn hS hw hsum
  set P : _ → Prop := fun x => (α / 2) * (n : ℝ) ≤ (w x : ℝ) with hP
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hsplit := Finset.sum_filter_add_sum_filter_not S P (fun x => (w x : ℝ))
  have hT : ∑ x ∈ S.filter P, (w x : ℝ) ≤ ((S.filter P).card : ℝ) * n := by
    have := Finset.sum_le_card_nsmul (S.filter P) (fun x => (w x : ℝ)) (n : ℝ)
      (fun x hx => by exact_mod_cast hw x (Finset.mem_filter.mp hx).1)
    simpa [nsmul_eq_mul] using this
  have hU : ∑ x ∈ S.filter (fun x => ¬ P x), (w x : ℝ) ≤
      ((S.filter (fun x => ¬ P x)).card : ℝ) * ((α / 2) * n) := by
    have := Finset.sum_le_card_nsmul (S.filter (fun x => ¬ P x)) (fun x => (w x : ℝ))
      ((α / 2) * n) (fun x hx => le_of_lt (not_le.mp (Finset.mem_filter.mp hx).2))
    simpa [nsmul_eq_mul] using this
  have hcard : ((S.filter (fun x => ¬ P x)).card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le _ _
  have hU' : ∑ x ∈ S.filter (fun x => ¬ P x), (w x : ℝ) ≤ (n : ℝ) ^ 2 * ((α / 2) * n) := by
    have hpos : 0 ≤ (α / 2) * (n : ℝ) := by positivity
    calc _ ≤ _ := hU
      _ ≤ (S.card : ℝ) * ((α / 2) * n) := mul_le_mul_of_nonneg_right hcard hpos
      _ ≤ _ := mul_le_mul_of_nonneg_right hS hpos
  have key : α * (n : ℝ) ^ 3 / 2 ≤ ((S.filter P).card : ℝ) * n := by
    nlinarith
  have : (α / 2) * (n : ℝ) ^ 2 * n ≤ ((S.filter P).card : ℝ) * n := by nlinarith
  exact le_of_mul_le_mul_right this hnr
