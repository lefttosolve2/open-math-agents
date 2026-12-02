import OMAReductions.R_Erdos389_erdos_389_R1_H1_R2
import Mathlib

open Finset (range)

/-!
# Step H1 of Erdos389.erdos_389.R1.H1.R2

For each 1 <= n <= 9 an explicit k works: the least ones (OEIS A375071) are
k = 1, 5, 4, 207, 206, 2475, 984, 8171, 8170. Each divisibility of the two products is checked by
the kernel with exact natural-number arithmetic.
-/

namespace OMA.Helpers389H1

theorem step : OMA.R_Erdos389_erdos_389_R1_H1_R2.H1 := by
  intro n h1 h9
  interval_cases n
  · exact ⟨1, by norm_num, (by decide +kernel)⟩
  · exact ⟨5, by norm_num, (by decide +kernel)⟩
  · exact ⟨4, by norm_num, (by decide +kernel)⟩
  · exact ⟨207, by norm_num, (by decide +kernel)⟩
  · exact ⟨206, by norm_num, (by decide +kernel)⟩
  · exact ⟨2475, by norm_num, (by decide +kernel)⟩
  · exact ⟨984, by norm_num, (by decide +kernel)⟩
  · exact ⟨8171, by norm_num, (by decide +kernel)⟩
  · exact ⟨8170, by norm_num, (by decide +kernel)⟩

end OMA.Helpers389H1

theorem OMA.solution : OMA.R_Erdos389_erdos_389_R1_H1_R2.H1 :=
  OMA.Helpers389H1.step
