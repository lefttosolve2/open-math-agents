import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2.H3 := by
  intro S T' hinj p
  rw [← Fintype.card_coe, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun t : S × S × S => t.2.1) ?_ (fun _ _ => Finset.mem_univ _)
  intro t ht t' ht' heq
  have ht1 : t.1 = p := (Finset.mem_filter.mp ht).2
  have ht'1 : t'.1 = p := (Finset.mem_filter.mp ht').2
  have hline : line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] = line[ℝ, (t'.1 : ℝ²), (t'.2.1 : ℝ²)] := by
    rw [congrArg Subtype.val (ht1.trans ht'1.symm), congrArg Subtype.val heq]
  exact hinj (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht').1 hline
