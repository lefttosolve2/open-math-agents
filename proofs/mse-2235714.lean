import OMAStatements.S_mse_2235714
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2235714.main := by
  intro n B l v hv h
  refine ⟨v, hv, ?_⟩
  have key : ∀ k : ℕ, (B ^ k).mulVec v = l ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  exact key 4
