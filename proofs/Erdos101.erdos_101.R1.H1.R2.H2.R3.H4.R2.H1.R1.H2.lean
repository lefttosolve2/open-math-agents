import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H1_R1
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos101_Up75891_H2

open EuclideanGeometry Finset
open scoped BigOperators Classical

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H1_R1.H2 := by
  intro η S W0 W1 B hη h1_le hW0S hW1S hdisj hheavy h16B hdeg hid
  let sh : ℝ² × ℝ² → ℕ := fun pq =>
    (W0.filter (fun x => (∃ L ∈ B, pq.1 ∈ L ∧ x ∈ L) ∧ (∃ L ∈ B, pq.2 ∈ L ∧ x ∈ L))).card
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
    have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
    nlinarith
  have hidR : (B.card : ℝ) + ∑ pq ∈ W1.offDiag, (sh pq : ℝ) =
      ∑ x ∈ W0, ((B.filter (fun L => x ∈ L)).card : ℝ) ^ 2 := by
    exact_mod_cast hid
  have hRHS_ge : (1 / 4 : ℝ) * η ^ 2 * (S.card : ℝ) ^ 3 ≤
      ∑ x ∈ W0, ((B.filter (fun L => x ∈ L)).card : ℝ) ^ 2 := by
    have h1 : (W0.card : ℝ) * (η * (S.card : ℝ)) ^ 2 ≤
        ∑ x ∈ W0, ((B.filter (fun L => x ∈ L)).card : ℝ) ^ 2 := by
      calc (W0.card : ℝ) * (η * (S.card : ℝ)) ^ 2
          = ∑ _x ∈ W0, (η * (S.card : ℝ)) ^ 2 := by simp
        _ ≤ ∑ x ∈ W0, ((B.filter (fun L => x ∈ L)).card : ℝ) ^ 2 :=
            Finset.sum_le_sum fun x hx =>
              pow_le_pow_left₀ (by positivity) (hdeg x hx) 2
    have hheavyR : (S.card : ℝ) ≤ 4 * (W0.card : ℝ) := by exact_mod_cast hheavy
    nlinarith [sq_nonneg (η * (S.card : ℝ))]
  have hB_le : (B.card : ℝ) ≤ (1 / 16 : ℝ) * η ^ 2 * (S.card : ℝ) ^ 3 := by
    have h16BR : 16 * (B.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by exact_mod_cast h16B
    have hS2_le : (S.card : ℝ) ^ 2 ≤ η ^ 2 * (S.card : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right h1_le (sq_nonneg (S.card : ℝ))
      linarith
    linarith
  have hsum_ge : (3 / 16 : ℝ) * η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ pq ∈ W1.offDiag, (sh pq : ℝ) := by
    linarith
  have hW1_le : 4 * (W1.card : ℝ) ≤ 3 * (S.card : ℝ) := by
    have hunion_sub : W0 ∪ W1 ⊆ S := Finset.union_subset hW0S hW1S
    have hadd : W0.card + W1.card ≤ S.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hunion_sub
    have hnat : 4 * W1.card ≤ 3 * S.card := by omega
    exact_mod_cast hnat
  have hoff_le : (W1.offDiag.card : ℝ) ≤ (9 / 16 : ℝ) * (S.card : ℝ) ^ 2 := by
    have hoff_nat : W1.offDiag.card ≤ W1.card * W1.card := by
      rw [Finset.offDiag_card]; exact Nat.sub_le _ _
    have hoff_r : (W1.offDiag.card : ℝ) ≤ (W1.card : ℝ) ^ 2 := by
      have : (W1.offDiag.card : ℝ) ≤ (W1.card : ℝ) * (W1.card : ℝ) := by exact_mod_cast hoff_nat
      linarith [sq (W1.card : ℝ)]
    have hW1_nn : (0 : ℝ) ≤ (W1.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hne : W1.offDiag.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum_ge
    have hpos : 0 < (3 / 16 : ℝ) * η ^ 2 * (S.card : ℝ) ^ 3 := by positivity
    linarith
  by_contra hnone
  push Not at hnone
  have hlt : ∑ pq ∈ W1.offDiag, (sh pq : ℝ) <
      ∑ _pq ∈ W1.offDiag, ((1 / 3 : ℝ) * η ^ 2 * (S.card : ℝ)) := by
    apply Finset.sum_lt_sum_of_nonempty hne
    intro pq hpq
    rcases Finset.mem_offDiag.mp hpq with ⟨hp1, hp2, hneq⟩
    exact hnone pq.1 hp1 pq.2 hp2 hneq
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  have hmul : (W1.offDiag.card : ℝ) * ((1 / 3 : ℝ) * η ^ 2 * (S.card : ℝ)) ≤
      (3 / 16 : ℝ) * η ^ 2 * (S.card : ℝ) ^ 3 := by
    have hcoeff_nn : 0 ≤ (1 / 3 : ℝ) * η ^ 2 * (S.card : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hoff_le hcoeff_nn
    linarith
  linarith

end OMA.Proof_Erdos101_Up75891_H2

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H1_R1.H2 :=
  OMA.Proof_Erdos101_Up75891_H2.solution_aux
