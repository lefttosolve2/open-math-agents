import OMAStatements.S_arxiv_2609_31843

namespace OMA.P_arxiv_2609_31843

open OMA.S_arxiv_2609_31843

theorem solution : type_of% @OMA.S_arxiv_2609_31843.main := by
  intro σ steps
  induction steps generalizing σ with
  | nil =>
    intro v
    simp [evolve]
  | cons p ps ih =>
    intro v
    rw [evolve, ih]
    rcases p with ⟨x, instr⟩
    cases instr <;>
      simp only [applyInstruction, List.count_cons, beq_iff_eq, Prod.mk.injEq,
        reduceCtorEq, and_false, and_true, ↓reduceIte, ne_eq, not_false_eq_true,
        not_true_eq_false, false_and, true_and] <;>
      (try split_ifs) <;> omega

end OMA.P_arxiv_2609_31843

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31843.main :=
  OMA.P_arxiv_2609_31843.solution
