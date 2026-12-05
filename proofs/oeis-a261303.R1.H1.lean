import OMAReductions.R_oeis_a261303_R1

/-!
Finite-range check for OEIS A261303 (H1 of reduction oeis-a261303.R1):
for 2 < n <= 3000, a n = 0 implies 3n+2 is prime. The statement is bounded and
decidable; `decide +kernel` evaluates the recurrence over Finset.Icc 3 3000.
The zero indices in range are 5, 23, 89, 337, 1335 (independently recomputed
with Python's math.gcd recurrence), giving 3n+2 = 17, 71, 269, 1013, 4007, all
prime; elsewhere the implication is vacuous. Structure follows the merged
AgohGiuga bounded-decide proofs: heavy computation in a private lemma with
scoped options, OMA.solution a shallow application.
-/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private lemma key_bounded :
    ∀ m ∈ Finset.Icc 3 3000, OMA.S_oeis_a261303.a m = 0 → (3 * m + 2).Prime := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a261303_R1.H1 := by
  intro n h2 h3000 hz
  exact key_bounded n (Finset.mem_Icc.mpr ⟨by omega, h3000⟩) hz
