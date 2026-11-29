import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H2.R1.H2.R2.H1.R2.H1

Apply `triple_pencil_bound` from `OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2` at every `p ∈ S`,
and double-count point-line incidences over `B × S` using `3 ≤ (S.filter (· ∈ L)).card` per line.

Credit: @DPS0340
-/

namespace ProofR1H2R1H2R2H1R2H1

open EuclideanGeometry
open scoped Classical

theorem h1 : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2.H1 := by
  intro S X Y Z hXS hYS hZS B hB
  have hBS : ∀ L ∈ B, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
      x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L := by
    intro L hL
    obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hLxy, hzL⟩ := hB L hL
    exact ⟨x, hXS hx, y, hYS hy, z, hZS hz, hxy, hzx, hzy, hLxy, hzL⟩
  have hpencil : ∀ p ∈ S, 2 * (B.filter (fun L => p ∈ L)).card ≤ S.card - 1 :=
    fun p hp => OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2.triple_pencil_bound hBS hp
  have hge3 : ∀ L ∈ B, 3 ≤ (S.filter (fun p => p ∈ L)).card := by
    intro L hL
    obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hLxy, hzL⟩ := hBS L hL
    have hxL : x ∈ L := hLxy ▸ left_mem_affineSpan_pair ℝ x y
    have hyL : y ∈ L := hLxy ▸ right_mem_affineSpan_pair ℝ x y
    have hsub : ({x, y, z} : Finset ℝ²) ⊆ S.filter (fun q => q ∈ L) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hx, hxL⟩
      · exact Finset.mem_filter.mpr ⟨hy, hyL⟩
      · exact Finset.mem_filter.mpr ⟨hz, hzL⟩
    have h3 : ({x, y, z} : Finset ℝ²).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hzy.symm]
      · simp [hxy, hzx.symm]
    exact h3 ▸ Finset.card_le_card hsub
  have hbc : ∑ L ∈ B, (S.filter (fun p => p ∈ L)).card =
      ∑ p ∈ S, (B.filter (fun L => p ∈ L)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
  have hpair : 6 * B.card ≤ S.card * (S.card - 1) := by
    have h3B : 3 * B.card ≤ ∑ p ∈ S, (B.filter (fun L => p ∈ L)).card := by
      rw [← hbc]
      calc 3 * B.card = ∑ _L ∈ B, 3 := by simp [mul_comm]
        _ ≤ ∑ L ∈ B, (S.filter (fun p => p ∈ L)).card := Finset.sum_le_sum hge3
    calc 6 * B.card = 2 * (3 * B.card) := by omega
      _ ≤ 2 * ∑ p ∈ S, (B.filter (fun L => p ∈ L)).card := Nat.mul_le_mul_left 2 h3B
      _ = ∑ p ∈ S, 2 * (B.filter (fun L => p ∈ L)).card := Finset.mul_sum ..
      _ ≤ ∑ _p ∈ S, (S.card - 1) := Finset.sum_le_sum hpencil
      _ = S.card * (S.card - 1) := by simp
  exact ⟨hpencil, hpair⟩

end ProofR1H2R1H2R2H1R2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R2.H1 :=
  ProofR1H2R1H2R2H1R2H1.h1
