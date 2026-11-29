import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R3
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2.R1.H2.R3.H1

Credit: @DPS0340
-/

namespace W14P_variantslowerR1H2R1H1R2H2R1H2R3H1

open Real

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R3.H1 := by
  intro k N M M' a q a' q' S hk hq hq' hM' hIcc1 hIcc2 hfree
  have h1 : ∀ j ∈ Finset.Icc 1 M', a + (a' - 1) * q + (j - 1) * (q * q') = a + (a' + (j - 1) * q' - 1) * q := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have ha'1 : 1 ≤ a' := by
      have := (Finset.mem_Icc.mp (hIcc2 1 (Finset.mem_Icc.mpr ⟨le_rfl, hM'⟩))).1
      simpa using this
    have hsub : a' + (j - 1) * q' - 1 = (a' - 1) + (j - 1) * q' := by omega
    rw [hsub, add_mul, ← add_assoc, mul_assoc, mul_comm q q', ← mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [h1 j hj]
    exact hIcc1 _ (hIcc2 j hj)
  · ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hj, hmem⟩
      refine ⟨hj, hIcc2 j hj, ?_⟩
      rwa [← h1 j hj]
    · rintro ⟨hj, _, hmem⟩
      refine ⟨hj, ?_⟩
      rwa [h1 j hj]
  · rintro ⟨b, d, hd, hap⟩
    apply hfree
    have hb1 : 1 ≤ b := by
      have h0 := hap 0 (by omega)
      simp only [zero_mul, add_zero, Finset.mem_filter, Finset.mem_Icc] at h0
      exact h0.1.1
    refine ⟨a + (b - 1) * q, d * q, Nat.mul_pos hd hq, fun i hi => ?_⟩
    have hmi := (Finset.mem_filter.mp (hap i hi)).2
    have hsub : b + i * d - 1 = (b - 1) + i * d := by omega
    have heq : a + (b - 1) * q + i * (d * q) = a + (b + i * d - 1) * q := by
      rw [hsub, add_mul, ← add_assoc, mul_assoc]
    rwa [heq]

end W14P_variantslowerR1H2R1H1R2H2R1H2R3H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R3.H1 :=
  W14P_variantslowerR1H2R1H1R2H2R1H2R3H1.sol
