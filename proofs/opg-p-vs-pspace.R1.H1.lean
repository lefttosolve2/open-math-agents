import OMAReductions.R_opg_p_vs_pspace_R1
import Mathlib

/-!
The language defined by the monomial-horizon game is in PSPACE by definition, with the polynomial
`X ^ d + d` as the horizon; so if it is not in P it is the required separating language.
-/

open OMA.S_opg_p_vs_pspace Computability in
theorem OMA.solution : OMA.R_opg_p_vs_pspace_R1.H1 := by
  rintro ⟨d, V, hV, hL⟩
  refine ⟨_, ⟨Polynomial.X ^ d + Polynomial.C d, V, hV, fun x => ?_⟩, hL⟩
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
