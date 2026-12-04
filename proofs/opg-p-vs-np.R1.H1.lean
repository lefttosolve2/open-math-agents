import OMAReductions.R_opg_p_vs_np_R1
import Mathlib

/-!
A language with a polynomial-time verifier whose accepted witnesses have exact length
`|x| ^ d + d` is in NP, with the polynomial `X ^ d + d` as the witness bound. If it is not in P
then the two classes differ.
-/

open OMA.S_opg_p_vs_np in
theorem OMA.solution : OMA.R_opg_p_vs_np_R1.H1 := by
  rintro ⟨d, R, L, hR, hlen, hL, hnot⟩ heq
  have hNP : L ∈ NPClass := by
    refine ⟨Polynomial.X ^ d + Polynomial.C d, R, hR, fun x => ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    rw [hL x]
    constructor
    · rintro ⟨w, hw, hRw⟩
      exact ⟨w, hw.le, hRw⟩
    · rintro ⟨w, _, hRw⟩
      exact ⟨w, hlen x w hRw, hRw⟩
  rw [← heq] at hNP
  exact hnot hNP
