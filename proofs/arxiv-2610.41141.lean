import OMAStatements.S_arxiv_2610_41141
import Mathlib

/-!
Test against an arbitrary observable g: by the defining property of the adjoint and the
reproducing property, the pairing of the adjoint applied to the kernel feature at x with g
is the value of the Koopman image of g at x, which is g at the flowed state, i.e. the
pairing of the kernel feature at the flowed state with g.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_41141.main := by
  intro X H _ _ _ _ flow koopman acts t x
  apply ext_inner_right ℝ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left, RKHS.kerFun_inner, RKHS.kerFun_inner, acts]
