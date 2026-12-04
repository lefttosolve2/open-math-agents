import OMAStatements.S_arxiv_2404_15200

namespace OMA.X_arxiv_2404_15200

open OMA.S_arxiv_2404_15200

theorem sos (x y t : ℝ) :
    tau x y t =
      (3*t - (x+3*t)^3 - 6*(x+3*t)^2 + 12*(x+3*t)*y^2 - 12*(x+3*t) + 24*y^2 - 21/4)^2
      + ((2*y) * (3*(x+3*t+2)^2 - (2*y)^2))^2
      + 9/4 * ((x+3*t+2)^2 + (2*y)^2)^2 + 9/4 * (2*y)^2 + 9/16 := by
  unfold tau
  ring

end OMA.X_arxiv_2404_15200

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_15200.main := by
  intro x y t
  rw [OMA.X_arxiv_2404_15200.sos]
  positivity
