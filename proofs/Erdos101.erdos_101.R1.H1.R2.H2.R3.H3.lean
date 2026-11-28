import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3
import Mathlib

namespace E101W46323H3
open scoped Classical

lemma cherry_part {η : ℝ} (hη : 0 < η) {S W : Finset (EuclideanSpace ℝ (Fin 2))} (hWS : W ⊆ S)
    {B : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))}
    (hBcard : η * (S.card : ℝ) ^ 2 ≤ (B.card : ℝ))
    (hW1 : ∀ L ∈ B, (W.filter (fun p => p ∈ L)).card = 1) :
    η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ W, ((B.filter (fun L => p ∈ L)).card : ℝ) ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos S.card with hS0 | hSpos
  · simp only [hS0, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSr : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSpos
  have hW_le : (W.card : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hWS)
  have hinc_nat : ∑ p ∈ W, (B.filter (fun L => p ∈ L)).card = B.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hL1 : ∀ L ∈ B, (∑ p ∈ W, if p ∈ L then 1 else 0) = 1 := by
      intro L hL
      have h := hW1 L hL
      rwa [Finset.card_filter] at h
    rw [Finset.sum_congr rfl hL1, Finset.sum_const, smul_eq_mul, mul_one]
  have hinc : (∑ p ∈ W, ((B.filter (fun L => p ∈ L)).card : ℝ)) = (B.card : ℝ) := by
    exact_mod_cast hinc_nat
  let d : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => ((B.filter (fun L => p ∈ L)).card : ℝ)
  have hcs : (∑ p ∈ W, d p) ^ 2 ≤ (W.card : ℝ) * ∑ p ∈ W, d p ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  apply le_of_mul_le_mul_right _ hSr
  calc η ^ 2 * (S.card : ℝ) ^ 3 * (S.card : ℝ)
      = (η * (S.card : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ (B.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hBcard 2
    _ = (∑ p ∈ W, d p) ^ 2 := by rw [← hinc]
    _ ≤ (W.card : ℝ) * ∑ p ∈ W, d p ^ 2 := hcs
    _ ≤ (S.card : ℝ) * ∑ p ∈ W, d p ^ 2 :=
        mul_le_mul_of_nonneg_right hW_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = (∑ p ∈ W, d p ^ 2) * (S.card : ℝ) := mul_comm _ _

end E101W46323H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3.H3 := by
  intro η hη S W1 W2 hW1 hW2 B hBcard hB
  exact ⟨E101W46323H3.cherry_part hη hW1 hBcard (fun L hL => (hB L hL).1),
    E101W46323H3.cherry_part hη hW2 hBcard (fun L hL => (hB L hL).2)⟩
