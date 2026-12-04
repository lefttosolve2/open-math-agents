import OMAReductions.R_oeis_a063897_R1
import Mathlib

/-!
Step `oeis-a063897.R1.H1`.

A063897 restricted to `n ≤ 4`, where `F j = 2 ^ 2 ^ j + 1`: for each `n` an explicit `k`
is exhibited such that `k - F j` is prime for every `j ≤ n`. The finite family of primality
tests is certified by a single `decide` per `n`.
-/

namespace OMA.FermatShiftFin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c0 : ∀ j ∈ Finset.Icc 0 0,
    OMA.S_oeis_a063897.F j < 5 ∧ (5 - OMA.S_oeis_a063897.F j).Prime := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c1 : ∀ j ∈ Finset.Icc 0 1,
    OMA.S_oeis_a063897.F j < 8 ∧ (8 - OMA.S_oeis_a063897.F j).Prime := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c2 : ∀ j ∈ Finset.Icc 0 2,
    OMA.S_oeis_a063897.F j < 22 ∧ (22 - OMA.S_oeis_a063897.F j).Prime := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c3 : ∀ j ∈ Finset.Icc 0 3,
    OMA.S_oeis_a063897.F j < 274 ∧ (274 - OMA.S_oeis_a063897.F j).Prime := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c4 : ∀ j ∈ Finset.Icc 0 4,
    OMA.S_oeis_a063897.F j < 65704 ∧ (65704 - OMA.S_oeis_a063897.F j).Prime := by
  decide

end OMA.FermatShiftFin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a063897_R1.H1 := by
  intro n h4
  interval_cases n
  · exact ⟨5, fun j hj =>
      OMA.FermatShiftFin.c0 j (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj⟩)⟩
  · exact ⟨8, fun j hj =>
      OMA.FermatShiftFin.c1 j (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj⟩)⟩
  · exact ⟨22, fun j hj =>
      OMA.FermatShiftFin.c2 j (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj⟩)⟩
  · exact ⟨274, fun j hj =>
      OMA.FermatShiftFin.c3 j (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj⟩)⟩
  · exact ⟨65704, fun j hj =>
      OMA.FermatShiftFin.c4 j (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj⟩)⟩
