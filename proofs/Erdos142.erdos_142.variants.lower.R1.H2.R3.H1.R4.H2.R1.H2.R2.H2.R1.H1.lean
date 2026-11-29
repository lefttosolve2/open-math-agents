import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H2_R2_H2_R1.H1 := by
  intro K M T hT hM
  have hstep1 : ∀ t : ℕ, (T.filter (fun x => x ≤ t ∧ t < x + M)).card ^ 2 =
      ∑ x ∈ T, ∑ y ∈ T, if (x ≤ t ∧ t < x + M) ∧ (y ≤ t ∧ t < y + M) then 1 else 0 := by
    intro t
    rw [pow_two, Finset.card_filter, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> simp_all
  simp_rw [hstep1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  rw [← Finset.card_filter]
  have hxI := Finset.mem_Icc.mp (hT hx)
  have hyI := Finset.mem_Icc.mp (hT hy)
  have hfilt : (Finset.Icc 1 (K + M)).filter (fun t => (x ≤ t ∧ t < x + M) ∧ (y ≤ t ∧ t < y + M)) =
      Finset.Ico (max x y) (min x y + M) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hfilt, Nat.card_Ico]
