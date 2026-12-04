import OMAReductions.R_oeis_a071621_R1

-- Step oeis-a071621.R1.H2: hypothesis H2 of reduction oeis-a071621.R1
-- Mathematical proof and Lean classification: @RicoMinovo, reduction PR #135711.
-- @brennanmceachran registers that existing lemma as the proof of this desk step.
-- H2 := ∀ r : ℕ, r.Prime → r < 18 →     (¬ _root_.OMA.S_oeis_a071621.IsRepresentable r ↔       (r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 17))

theorem OMA.solution : OMA.R_oeis_a071621_R1.H2 := by
  exact OMA.R_oeis_a071621_R1.h2_true

