import OMAStatements.S_arxiv_2609_31843

/-!
Finite toppling mass balance, the whole formal target arxiv-2609.31843.

Source: Tobias Johnson, Matthew Junge, Josh Meisel, "Stationary activated
random walk: regularity, heavy tails, and remixing", Lemma 2.1, equation (5),
arXiv:2609.31843v1, https://doi.org/10.48550/arXiv.2609.31843.
Preprint; no refereed publication verified.

Statement and definitions: @Genbox, PR #174536.
Uses: #174536 (statement and definitions only).

The proof is an induction written from the update and list-count definitions.
No external proof code is copied. This proves the selected finite mass-balance
identity, not the paper's critical-exponent conjecture.
-/

open OMA.S_arxiv_2609_31843

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31843.main := by
  intro σ steps v
  induction steps generalizing σ with
  | nil => simp [evolve]
  | cons p ps ih =>
    rw [evolve, ih]
    rcases p with ⟨u, ins⟩
    cases ins <;> simp [applyInstruction, List.count_cons, beq_iff_eq] <;>
      split_ifs <;> omega
