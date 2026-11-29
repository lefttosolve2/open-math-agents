import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R4
import Mathlib
namespace OMAProof107326H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R4.H1 := by
  intro t s h hne hrel
  have ht0 : 1 - t 0 ≠ 0 := sub_ne_zero.mpr (hne 0).2.1.symm
  have hs0 : 1 - s 0 ≠ 0 := sub_ne_zero.mpr (hne 0).2.2.2.1.symm
  have ht2 : t 2 ≠ 0 := (hne 2).1
  have hs1 : s 1 ≠ 0 := (hne 1).2.2.1
  have hts2 : t 2 - s 2 ≠ 0 := sub_ne_zero.mpr (hne 2).2.2.2.2
  have r0 : t 0 / (1 - t 0) = h * s 0 / (1 - s 0) := by
    rw [div_eq_div_iff ht0 hs0]
    linear_combination hrel 0
  have key : h * (1 - t 1) / t 2 = (t 1 - s 1) / s 1 * ((1 - s 2) / (t 2 - s 2)) := by
    rw [div_mul_div_comm, div_eq_div_iff ht2 (mul_ne_zero hs1 hts2)]
    linear_combination (-(t 2 - s 2) - s 2 * (1 - t 2)) * hrel 1 + s 1 * (1 - t 1) * hrel 2
  calc (1 - t 1) * (t 0 / (1 - t 0)) / t 2 = s 0 / (1 - s 0) * (h * (1 - t 1) / t 2) := by
        rw [r0]; ring
    _ = s 0 / (1 - s 0) * ((t 1 - s 1) / s 1 * ((1 - s 2) / (t 2 - s 2))) := by rw [key]
    _ = _ := by ring

end OMAProof107326H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R4.H1 := OMAProof107326H1.main
