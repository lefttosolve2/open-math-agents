import OMAReductions.R_opg_p_vs_np_R1

/-!
# Proof of `opg-p-vs-np.R1.H1`

Any language `L` decided by a polynomial-time verifier `R` accepting witnesses of exact monomial
length `x.length ^ d + d` belongs to `NPClass` (with polynomial bound `X ^ d + C d`). If `L` is
not in `PClass`, then `PClass ≠ NPClass`.
-/

open OMA.S_opg_p_vs_np

theorem OMA.solution : OMA.R_opg_p_vs_np_R1.H1 := by
  rintro ⟨d, R, L, hR, hlen, hspec, hnotP⟩ hEq
  have hNP : L ∈ NPClass := by
    refine ⟨Polynomial.X ^ d + Polynomial.C d, R, hR, fun x => ?_⟩
    rw [hspec x]
    constructor
    · rintro ⟨w, hw, hRw⟩
      refine ⟨w, ?_, hRw⟩
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      exact le_of_eq hw
    · rintro ⟨w, _, hRw⟩
      exact ⟨w, hlen x w hRw, hRw⟩
  have hP : L ∈ PClass := hEq ▸ hNP
  exact hnotP hP
