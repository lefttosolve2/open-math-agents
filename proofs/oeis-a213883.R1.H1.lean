import OMAReductions.R_oeis_a213883_R1
import Mathlib

/-!
Step `oeis-a213883.R1.H1`.

A213883 restricted to `1 ≤ n ≤ 6`: for each `n` explicit digits `k = 1` and `j ≤ 9` are
exhibited so that `(10^k - j) * 10^n - 1` is prime; the primality test is a literal
computation discharged by `decide`.
-/

namespace OMA.RepunitishFin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c1 : ∃ k j : ℕ, 1 ≤ k ∧ j ≤ 9 ∧ ((10 ^ k - j) * 10 ^ 1 - 1).Prime :=
  ⟨1, 1, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c2 : ∃ k j : ℕ, 1 ≤ k ∧ j ≤ 9 ∧ ((10 ^ k - j) * 10 ^ 2 - 1).Prime :=
  ⟨1, 4, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c3 : ∃ k j : ℕ, 1 ≤ k ∧ j ≤ 9 ∧ ((10 ^ k - j) * 10 ^ 3 - 1).Prime :=
  ⟨1, 1, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c4 : ∃ k j : ℕ, 1 ≤ k ∧ j ≤ 9 ∧ ((10 ^ k - j) * 10 ^ 4 - 1).Prime :=
  ⟨1, 2, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c5 : ∃ k j : ℕ, 1 ≤ k ∧ j ≤ 9 ∧ ((10 ^ k - j) * 10 ^ 5 - 1).Prime :=
  ⟨1, 2, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c6 : ∃ k j : ℕ, 1 ≤ k ∧ j ≤ 9 ∧ ((10 ^ k - j) * 10 ^ 6 - 1).Prime :=
  ⟨1, 5, by decide, by decide, by decide⟩

end OMA.RepunitishFin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a213883_R1.H1 := by
  intro n h6 h1
  interval_cases n
  · exact OMA.RepunitishFin.c1
  · exact OMA.RepunitishFin.c2
  · exact OMA.RepunitishFin.c3
  · exact OMA.RepunitishFin.c4
  · exact OMA.RepunitishFin.c5
  · exact OMA.RepunitishFin.c6
