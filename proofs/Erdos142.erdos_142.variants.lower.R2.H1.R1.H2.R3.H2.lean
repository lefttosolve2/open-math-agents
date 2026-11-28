import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R3.H2
-- Credit: @mijuny

namespace Pre37515H2

open Filter

theorem prove_H2 :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3.H2 := by
  intro d hd0 hd hbound
  rw [← summable_condensed_iff_of_nonneg hd0 (fun _ _ _ h => hd h)]
  have hsum : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1) ^ 2) := by
    have h2 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h2
  obtain ⟨M, hM⟩ := eventually_atTop.1 hbound
  rw [← summable_nat_add_iff M]
  refine Summable.of_nonneg_of_le (fun m => by have := hd0 (2 ^ (m + M)); positivity)
    (fun m => ?_) ((summable_nat_add_iff M).mpr hsum)
  simpa [mul_comm] using hM (m + M) (Nat.le_add_left M m)

end Pre37515H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3.H2 :=
  Pre37515H2.prove_H2
