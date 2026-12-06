import OMAStatements.S_mo_162254

/-!
# Proof of MathOverflow 162254

We verify the four concrete two-outcome one-jump equalities and inequalities defined in
`OMA.S_mo_162254`.
-/

namespace OMA.S_mo_162254_proof

open OMA.S_mo_162254

private lemma main_proof : type_of% @OMA.S_mo_162254.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_two, jumpX]
  · intro i
    fin_cases i <;> norm_num [jumpK₁, jumpK₂, terminalV₁, terminalV₂, jumpX]
  · simp [Fin.sum_univ_two, terminalV₁, jumpK₁, jumpX]; norm_num
  · simp [Fin.sum_univ_two, terminalV₂, jumpK₂, jumpX]; norm_num
  · intro i
    fin_cases i <;> norm_num [terminalV₁, terminalV₂, jumpK₁, jumpK₂, jumpX]

end OMA.S_mo_162254_proof

open OMA.S_mo_162254_proof in
theorem OMA.solution : type_of% @OMA.S_mo_162254.main := main_proof
