import OMAReductions.R_mo_230382_R1
import Mathlib

/-!
# Proof of `mo-230382.R1.H1`

Take `m₀ = N - 1`, `m₁ = 1` and `j = r`: then `C(N-1, r) * C(1, 0) = C(N-1, r)`.
-/

theorem OMA.solution : OMA.R_mo_230382_R1.H1 := by
  intro N r hN hr hrN
  exact ⟨N - 1, 1, r, by omega, le_rfl, by omega, le_rfl, by simp⟩
