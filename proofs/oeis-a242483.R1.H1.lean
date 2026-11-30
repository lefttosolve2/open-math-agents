import OMAReductions.R_oeis_a242483_R1
import Mathlib

/-! At n = 1 every residue is taken modulo 1, so v 1 = 0; and v n = 1 excludes v n = 2. -/

theorem A242483Fwd : ∀ n : ℕ, 1 ≤ n → OMA.S_oeis_a242483.v n = 1 →
    ¬ (n = 1 ∨ OMA.S_oeis_a242483.v n = 2) := by
  intro n _ h
  rintro (rfl | h2)
  · simp [OMA.S_oeis_a242483.v, Nat.mod_one] at h
  · omega

theorem OMA.solution : OMA.R_oeis_a242483_R1.H1 := A242483Fwd
