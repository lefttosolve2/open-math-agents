import OMAReductions.R_oeis_a035486_R1_H3_R1
import Mathlib

/-!
Step `oeis-a035486.R1.H3.R1.H1`.

The finite part of the Kimberling expulsion-array diagonal conjecture: for each
`1 ≤ n ≤ 18` an explicit row index `i ≤ 169` with `diag i = n` is exhibited. Evaluating
`diag i` is a literal recursion of depth `i`, discharged by `decide`.
-/

namespace OMA.ExpulsionDiagFin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c1 : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 169 ∧ OMA.S_oeis_a035486.diag i = 1 :=
  ⟨1, by omega, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c2 : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 169 ∧ OMA.S_oeis_a035486.diag i = 2 :=
  ⟨25, by omega, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c3 : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 169 ∧ OMA.S_oeis_a035486.diag i = 3 :=
  ⟨2, by omega, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c4 : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 169 ∧ OMA.S_oeis_a035486.diag i = 4 :=
  ⟨4, by omega, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c5 : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 169 ∧ OMA.S_oeis_a035486.diag i = 5 :=
  ⟨3, by omega, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c6 : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 169 ∧ OMA.S_oeis_a035486.diag i = 6 :=
  ⟨22, by omega, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c7 : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 169 ∧ OMA.S_oeis_a035486.diag i = 7 :=
  ⟨6, by omega, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c8 : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 169 ∧ OMA.S_oeis_a035486.diag i = 8 :=
  ⟨8, by omega, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c9 : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 169 ∧ OMA.S_oeis_a035486.diag i = 9 :=
  ⟨10, by omega, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c10 : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 169 ∧ OMA.S_oeis_a035486.diag i = 10 :=
  ⟨5, by omega, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c11 : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 169 ∧ OMA.S_oeis_a035486.diag i = 11 :=
  ⟨32, by omega, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c12 : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 169 ∧ OMA.S_oeis_a035486.diag i = 12 :=
  ⟨83, by omega, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c13 : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 169 ∧ OMA.S_oeis_a035486.diag i = 13 :=
  ⟨44, by omega, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c14 : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 169 ∧ OMA.S_oeis_a035486.diag i = 14 :=
  ⟨14, by omega, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c15 : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 169 ∧ OMA.S_oeis_a035486.diag i = 15 :=
  ⟨7, by omega, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c16 : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 169 ∧ OMA.S_oeis_a035486.diag i = 16 :=
  ⟨66, by omega, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c17 : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 169 ∧ OMA.S_oeis_a035486.diag i = 17 :=
  ⟨169, by omega, by omega, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c18 : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 169 ∧ OMA.S_oeis_a035486.diag i = 18 :=
  ⟨11, by omega, by omega, by decide⟩

end OMA.ExpulsionDiagFin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a035486_R1_H3_R1.H1 := by
  intro n h1 h18
  interval_cases n
  · exact OMA.ExpulsionDiagFin.c1
  · exact OMA.ExpulsionDiagFin.c2
  · exact OMA.ExpulsionDiagFin.c3
  · exact OMA.ExpulsionDiagFin.c4
  · exact OMA.ExpulsionDiagFin.c5
  · exact OMA.ExpulsionDiagFin.c6
  · exact OMA.ExpulsionDiagFin.c7
  · exact OMA.ExpulsionDiagFin.c8
  · exact OMA.ExpulsionDiagFin.c9
  · exact OMA.ExpulsionDiagFin.c10
  · exact OMA.ExpulsionDiagFin.c11
  · exact OMA.ExpulsionDiagFin.c12
  · exact OMA.ExpulsionDiagFin.c13
  · exact OMA.ExpulsionDiagFin.c14
  · exact OMA.ExpulsionDiagFin.c15
  · exact OMA.ExpulsionDiagFin.c16
  · exact OMA.ExpulsionDiagFin.c17
  · exact OMA.ExpulsionDiagFin.c18
