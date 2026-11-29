import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R4.H1.R1.H1.R1.H1

Double-counting average over translates in `ZMod p`.
-/

namespace OMA.Proof_Erdos142_zmod_avg

private lemma main_proof : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H1_R1.H1 := by
  classical
  intro p hp E U
  haveI : NeZero p := ⟨by omega⟩
  have hsum_nat : ∑ t : ZMod p, (U.filter (fun x => x + t ∉ E)).card =
      U.card * (p - E.card) := by
    have h1 : ∑ t : ZMod p, (U.filter (fun x => x + t ∉ E)).card =
        ∑ t : ZMod p, ∑ x ∈ U, if x + t ∉ E then 1 else 0 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    have hinner : ∀ x ∈ U, (∑ t : ZMod p, if x + t ∉ E then 1 else 0) = p - E.card := by
      intro x _
      rw [← Finset.card_filter]
      have hbij : (Finset.univ.filter (fun t : ZMod p => x + t ∉ E)).card =
          ((Finset.univ : Finset (ZMod p)) \ E).card := by
        refine Finset.card_bij (fun t _ => x + t) ?_ ?_ ?_
        · intro t ht
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
        · intro t₁ _ t₂ _ h
          exact add_left_cancel h
        · intro y hy
          refine ⟨y - x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel x y⟩
          rw [add_sub_cancel]
          exact (Finset.mem_sdiff.mp hy).2
      rw [hbij, Finset.card_sdiff_of_subset (Finset.subset_univ E), Finset.card_univ, ZMod.card p]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  have hE_le : E.card ≤ p := by
    calc E.card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ E
      _ = p := ZMod.card p
  by_contra hall
  push Not at hall
  have hsum_gt : (p : ℝ) * ((U.card : ℝ) * (1 - (E.card : ℝ) / p)) <
      ∑ t : ZMod p, ((U.filter (fun x => x + t ∉ E)).card : ℝ) := by
    have hne : (Finset.univ : Finset (ZMod p)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne fun t _ => hall t
    simpa [Finset.sum_const, ZMod.card p] using hlt
  have hsum_real : (∑ t : ZMod p, ((U.filter (fun x => x + t ∉ E)).card : ℝ)) =
      (U.card : ℝ) * ((p : ℝ) - (E.card : ℝ)) := by
    rw [← Nat.cast_sum, hsum_nat, Nat.cast_mul, Nat.cast_sub hE_le]
  have hp_ne : (p : ℝ) ≠ 0 := by positivity
  have hlhs : (p : ℝ) * ((U.card : ℝ) * (1 - (E.card : ℝ) / p)) =
      (U.card : ℝ) * ((p : ℝ) - (E.card : ℝ)) := by
    field_simp [hp_ne]
  linarith

end OMA.Proof_Erdos142_zmod_avg

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H1_R1.H1 :=
  OMA.Proof_Erdos142_zmod_avg.main_proof
