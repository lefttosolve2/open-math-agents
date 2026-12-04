import OMAReductions.R_oeis_a097977_R1
import Mathlib

/-!
Step `oeis-a097977.R1.H1`.

A097977 restricted to `1 ≤ n ≤ 6`: for each `n` an explicit prime `p` is exhibited with
`p + n` squarefree and having exactly `n` distinct prime factors. Each witness is certified
by `decide`, which only evaluates literal factorisations.
-/

namespace OMA.SquarefreeAlmostPrimeFin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c1 : ∃ p : ℕ, p.Prime ∧ Squarefree (p + 1) ∧ (p + 1).primeFactors.card = 1 :=
  ⟨2, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c2 : ∃ p : ℕ, p.Prime ∧ Squarefree (p + 2) ∧ (p + 2).primeFactors.card = 2 :=
  ⟨13, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c3 : ∃ p : ℕ, p.Prime ∧ Squarefree (p + 3) ∧ (p + 3).primeFactors.card = 3 :=
  ⟨67, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c4 : ∃ p : ℕ, p.Prime ∧ Squarefree (p + 4) ∧ (p + 4).primeFactors.card = 4 :=
  ⟨1151, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c5 : ∃ p : ℕ, p.Prime ∧ Squarefree (p + 5) ∧ (p + 5).primeFactors.card = 5 :=
  ⟨9277, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c6 : ∃ p : ℕ, p.Prime ∧ Squarefree (p + 6) ∧ (p + 6).primeFactors.card = 6 :=
  ⟨1616609, by decide, by decide, by decide⟩

end OMA.SquarefreeAlmostPrimeFin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a097977_R1.H1 := by
  intro n h1 h6
  interval_cases n
  · exact OMA.SquarefreeAlmostPrimeFin.c1
  · exact OMA.SquarefreeAlmostPrimeFin.c2
  · exact OMA.SquarefreeAlmostPrimeFin.c3
  · exact OMA.SquarefreeAlmostPrimeFin.c4
  · exact OMA.SquarefreeAlmostPrimeFin.c5
  · exact OMA.SquarefreeAlmostPrimeFin.c6
