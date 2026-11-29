import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R2

-- Prepared by the owner’s Claude Code team, reviewed and submitted with Codex.
import Mathlib

/-!
# Triples through a fixed point (`Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R3.H3.R2.H2`)

With the first point fixed, `e ↦ e.2.1` is injective (equal second points span equal lines), and
it lands in `S2`; with the second point fixed, `e ↦ e.1` is injective and lands in `S1`.
-/

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R2.H2 := by
  classical
  intro S S1 S2 S3 T' hinj hmem p
  constructor
  · apply Finset.card_le_card_of_injOn (fun e : S × S × S => ((e.2.1 : ℝ²)))
      (s := T'.filter (fun e => e.1 = p)) (t := S2)
    · intro e he
      exact (hmem e (Finset.mem_filter.mp (Finset.mem_coe.mp he)).1).2.1
    · intro e he e' he' heq
      have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp he)
      have h1' := Finset.mem_filter.mp (Finset.mem_coe.mp he')
      apply hinj (Finset.mem_coe.mpr h1.1) (Finset.mem_coe.mpr h1'.1)
      simp only at heq ⊢
      rw [h1.2, h1'.2, heq]
  · apply Finset.card_le_card_of_injOn (fun e : S × S × S => ((e.1 : ℝ²)))
      (s := T'.filter (fun e => e.2.1 = p)) (t := S1)
    · intro e he
      exact (hmem e (Finset.mem_filter.mp (Finset.mem_coe.mp he)).1).1
    · intro e he e' he' heq
      have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp he)
      have h1' := Finset.mem_filter.mp (Finset.mem_coe.mp he')
      apply hinj (Finset.mem_coe.mpr h1.1) (Finset.mem_coe.mpr h1'.1)
      simp only at heq ⊢
      rw [h1.2, h1'.2, heq]
