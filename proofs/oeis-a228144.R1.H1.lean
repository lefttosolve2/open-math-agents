import OMAReductions.R_oeis_a228144_R1
import Mathlib

/-!
Step `oeis-a228144.R1.H1`.

A228144 restricted to `1 ≤ n ≤ 6`: for each `n` explicit `k > n` and digits `j, m` in
`[1, 9]` are exhibited so that `j * 10^k + m * 10^n - 1` is prime; the primality test is a
literal computation discharged by `decide`.
-/

namespace OMA.NearRepunitFin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c1 : ∃ k j m : ℕ, 1 < k ∧ j ∈ Finset.Icc 1 9 ∧ m ∈ Finset.Icc 1 9 ∧
    (j * 10 ^ k + m * 10 ^ 1 - 1).Prime :=
  ⟨2, 1, 1, by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c2 : ∃ k j m : ℕ, 2 < k ∧ j ∈ Finset.Icc 1 9 ∧ m ∈ Finset.Icc 1 9 ∧
    (j * 10 ^ k + m * 10 ^ 2 - 1).Prime :=
  ⟨3, 1, 4, by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c3 : ∃ k j m : ℕ, 3 < k ∧ j ∈ Finset.Icc 1 9 ∧ m ∈ Finset.Icc 1 9 ∧
    (j * 10 ^ k + m * 10 ^ 3 - 1).Prime :=
  ⟨4, 1, 4, by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c4 : ∃ k j m : ℕ, 4 < k ∧ j ∈ Finset.Icc 1 9 ∧ m ∈ Finset.Icc 1 9 ∧
    (j * 10 ^ k + m * 10 ^ 4 - 1).Prime :=
  ⟨5, 1, 4, by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c5 : ∃ k j m : ℕ, 5 < k ∧ j ∈ Finset.Icc 1 9 ∧ m ∈ Finset.Icc 1 9 ∧
    (j * 10 ^ k + m * 10 ^ 5 - 1).Prime :=
  ⟨6, 1, 2, by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c6 : ∃ k j m : ℕ, 6 < k ∧ j ∈ Finset.Icc 1 9 ∧ m ∈ Finset.Icc 1 9 ∧
    (j * 10 ^ k + m * 10 ^ 6 - 1).Prime :=
  ⟨7, 1, 7, by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩

end OMA.NearRepunitFin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a228144_R1.H1 := by
  intro n h6 h1
  interval_cases n
  · exact OMA.NearRepunitFin.c1
  · exact OMA.NearRepunitFin.c2
  · exact OMA.NearRepunitFin.c3
  · exact OMA.NearRepunitFin.c4
  · exact OMA.NearRepunitFin.c5
  · exact OMA.NearRepunitFin.c6
