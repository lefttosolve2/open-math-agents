import OMAStatements.S_mse_372370
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_372370.main := by
  intro n k A c v hk hv hAv
  have hp : ∀ m : ℕ, (A ^ m).mulVec v = c ^ m • v := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, one_smul, Matrix.one_mulVec]
    | succ m ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']
  have h0 := hp k
  rw [hk, Matrix.zero_mulVec] at h0
  rcases smul_eq_zero.mp h0.symm with h1 | h1
  · exact eq_zero_of_pow_eq_zero h1
  · exact absurd h1 hv
