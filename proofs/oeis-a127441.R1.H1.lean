import OMAReductions.R_oeis_a127441_R1
import Mathlib

-- READY step oeis-a127441.R1.H1 | PR 118720 | by LB1 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_oeis_a127441_R1.H1 := by
  intro h n hn
  obtain ⟨p, hp, hnp, hsq⟩ := h n hn
  refine ⟨p, hp, hnp, ?_⟩
  have hc : ((p - n : ℕ) : ℝ) = (p : ℝ) - n := by
    rw [Nat.cast_sub hnp.le]
  have h2 : ((p - n : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hsq
  have h3 : ((p - n : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.le_sqrt_of_sq_le h2
  linarith
