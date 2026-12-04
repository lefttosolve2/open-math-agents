import OMAStatements.S_arxiv_2609_31843
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31843.main := by
  intro σ steps
  induction steps generalizing σ with
  | nil => intro v; simp [OMA.S_arxiv_2609_31843.evolve]
  | cons p ps ih =>
    intro v
    simp only [OMA.S_arxiv_2609_31843.evolve]
    rw [ih]
    obtain ⟨a, i⟩ := p
    cases i <;> simp only [OMA.S_arxiv_2609_31843.applyInstruction, List.count_cons, beq_iff_eq, Prod.mk.injEq, reduceCtorEq, and_true, true_and, and_false, false_and, ne_eq, not_false_eq_true, not_true_eq_false, if_false, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] <;> (try split_ifs) <;> omega
