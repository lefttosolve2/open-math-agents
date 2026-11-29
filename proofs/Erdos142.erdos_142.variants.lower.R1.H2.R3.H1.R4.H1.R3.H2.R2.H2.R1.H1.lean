import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R2_H2_R1
import Mathlib

/-!
# A one-point progression carries density 1

Step H1 of reduction R1.H2.R3.H1.R4.H1.R3.H2.R2.H2.R1 of Erdős 142 (reduction by @malotho): if
S ⊆ [1, N] is nonempty with 10 |S| ≤ 9 N, then some one-term progression {a + 1} inside [1, N]
meets S in at least (1 + 1/9) |S| / N points. A trivial base case.

Proof. Take x in S and a = x - 1. The progression is {x}, which meets S in one point, and
(1 + 1/9) |S| / N ≤ (10/9)(9/10) = 1.
-/

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R2_H2_R1.H1 := by
  intro N S hN hS hc h10
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hc
  have hx' := Finset.mem_Icc.mp (hS hx)
  refine ⟨x - 1, ?_, ?_⟩
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have himg : ((Finset.Icc 1 1).image (fun j => x - 1 + 1 * j)) ∩ S = {x} := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, _⟩
        omega
      · intro h
        rw [h]
        exact ⟨⟨1, ⟨le_refl 1, le_refl 1⟩, by omega⟩, hx⟩
    rw [himg, Finset.card_singleton]
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have h10R : 10 * (S.card : ℝ) ≤ 9 * (N : ℝ) := by exact_mod_cast h10
    have hd : (S.card : ℝ) / (N : ℝ) ≤ 9 / 10 := by
      rw [div_le_iff₀ hNR]
      linarith
    push_cast
    linarith
