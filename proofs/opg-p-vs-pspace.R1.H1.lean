import OMAReductions.R_opg_p_vs_pspace_R1

/-!
# Proof of `opg-p-vs-pspace.R1.H1`

Any alternating bit-game language with polynomial-time referee `V` and monomial horizon
`2 * ((encodeNat x).length ^ d + d)` belongs to `InPSPACE` via the polynomial `X ^ d + C d`.
If that language does not lie in `InP`, then it witnesses `∃ L, InPSPACE L ∧ ¬ InP L`.
-/

open OMA.S_opg_p_vs_pspace Computability

theorem OMA.solution : OMA.R_opg_p_vs_pspace_R1.H1 := by
  rintro ⟨d, V, hV, hnotP⟩
  refine ⟨fun x : ℕ =>
      gameVal (fun r => V (Nat.pair x r)) (2 * ((encodeNat x).length ^ d + d)) [],
    ⟨Polynomial.X ^ d + Polynomial.C d, V, hV, fun x => ?_⟩, hnotP⟩
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
