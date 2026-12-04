import OMAReductions.R_oeis_a068704_R1
import Mathlib

/-!
Step `oeis-a068704.R1.H1`.

A068704 restricted to `1 ≤ n ≤ 10`: for each `n` an explicit `k ≥ 1` is exhibited such that
the base-10 concatenation `n^k n^(k-1) ... n 1` is prime. Each witness is a literal
computation discharged by `decide`.
-/

namespace OMA.PowerConcatFin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c1 : ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (OMA.S_oeis_a068704.powerConcat 1 k) :=
  ⟨1, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c2 : ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (OMA.S_oeis_a068704.powerConcat 2 k) :=
  ⟨2, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c3 : ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (OMA.S_oeis_a068704.powerConcat 3 k) :=
  ⟨1, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c4 : ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (OMA.S_oeis_a068704.powerConcat 4 k) :=
  ⟨1, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c5 : ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (OMA.S_oeis_a068704.powerConcat 5 k) :=
  ⟨2, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c6 : ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (OMA.S_oeis_a068704.powerConcat 6 k) :=
  ⟨1, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c7 : ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (OMA.S_oeis_a068704.powerConcat 7 k) :=
  ⟨1, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c8 : ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (OMA.S_oeis_a068704.powerConcat 8 k) :=
  ⟨2, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c9 : ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (OMA.S_oeis_a068704.powerConcat 9 k) :=
  ⟨2, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c10 : ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (OMA.S_oeis_a068704.powerConcat 10 k) :=
  ⟨1, by omega, by decide⟩

end OMA.PowerConcatFin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a068704_R1.H1 := by
  intro n h1 h10
  interval_cases n
  · exact OMA.PowerConcatFin.c1
  · exact OMA.PowerConcatFin.c2
  · exact OMA.PowerConcatFin.c3
  · exact OMA.PowerConcatFin.c4
  · exact OMA.PowerConcatFin.c5
  · exact OMA.PowerConcatFin.c6
  · exact OMA.PowerConcatFin.c7
  · exact OMA.PowerConcatFin.c8
  · exact OMA.PowerConcatFin.c9
  · exact OMA.PowerConcatFin.c10
