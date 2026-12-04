import OMAStatements.S_arxiv_2010_12058
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_12058.main := by
  intro n s X Y Z _ _ _ hadd horth
  have horth' : Z.transpose * Y = 0 := by
    have := congrArg Matrix.transpose horth
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
  have h1 : X.transpose * X = Y.transpose * Y + Z.transpose * Z := by
    rw [hadd, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, horth,
      horth', add_zero, zero_add]
  refine ⟨h1, ?_⟩
  intro Q U V R S T hX hY hZ hQ hU hV _ _ _
  have key : ∀ (W P : Matrix (Fin n) (Fin s) ℝ) (M : Matrix (Fin s) (Fin s) ℝ), W = P * M →
      P.transpose * P = 1 → W.transpose * W = M.transpose * M := by
    intro W P M hW hP
    rw [hW, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P.transpose, hP,
      Matrix.one_mul]
  rw [← key X Q R hX hQ, ← key Y U S hY hU, ← key Z V T hZ hV]
  exact h1
