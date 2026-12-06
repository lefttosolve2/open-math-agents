import OMAReductions.R_oeis_a216495_R1

-- Step oeis-a216495.R1.H2: hypothesis H2 of reduction oeis-a216495.R1
-- Credit: @xiehaifeng717-ui
-- H2 := ∀ p : ℕ, p.Prime → p < 38 →     (¬ _root_.OMA.S_oeis_a216495.IsTerm p ↔       (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 13 ∨ p = 37))

theorem OMA.solution : OMA.R_oeis_a216495_R1.H2 :=
  OMA.R_oeis_a216495_R1.h2_true

