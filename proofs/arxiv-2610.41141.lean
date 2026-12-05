import OMAStatements.S_arxiv_2610_41141

namespace OMA.P_arxiv_2610_41141
open OMA.S_arxiv_2610_41141
open scoped NNReal

theorem solution : ∀ {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ]
    (flow : ℝ≥0 → X → X) (koopman : ℝ≥0 → H →L[ℝ] H)
    (acts : ∀ t (g : H) x, koopman t g x = g (flow t x)),
    ∀ t x, (koopman t).adjoint (RKHS.kerFun H x (1 : ℝ)) =
      RKHS.kerFun H (flow t x) (1 : ℝ) := by
  intro X H _ _ _ _ flow koopman acts t x
  refine ext_inner_left ℝ fun g => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, RKHS.inner_kerFun, RKHS.inner_kerFun, acts]

end OMA.P_arxiv_2610_41141

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_41141.main := OMA.P_arxiv_2610_41141.solution
