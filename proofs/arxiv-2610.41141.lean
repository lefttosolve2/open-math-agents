import OMAStatements.S_arxiv_2610_41141
import Mathlib

-- Proof of pending statement arxiv-2610.41141 (pull request 141523), verified faithful against
-- Wentao Tang, Koopman-Lyapunov and Koopman-Riccati Controller Synthesis, Proposition 2.14.

open scoped NNReal RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_41141.main := by
  intro X H _ _ _ _ flow koopman acts t x
  apply ext_inner_left ℝ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right, RKHS.inner_kerFun, RKHS.inner_kerFun,
      acts t g x]
