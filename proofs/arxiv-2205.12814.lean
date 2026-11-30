import OMAStatements.S_arxiv_2205_12814
import Mathlib

theorem OMA.rot_rot {m n : ℕ} (c : Fin m × Fin n) :
    OMA.S_arxiv_2205_12814.rotate (OMA.S_arxiv_2205_12814.rotate c) = c := by
  simp [OMA.S_arxiv_2205_12814.rotate]

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_12814.main := by
  intro m n lam μ
  open OMA.S_arxiv_2205_12814 in
  have hmem : ∀ (A B : YoungDiagram) (c : Fin m × Fin n),
      c ∈ poincareDual (cells (m := m) (n := n) A) \ cells B →
      rotate c ∈ poincareDual (cells (m := m) (n := n) B) \ cells A := by
    intro A B c hc
    simp only [poincareDual, Set.mem_diff, Set.mem_setOf_eq] at hc ⊢
    rw [OMA.rot_rot]
    exact ⟨hc.2, hc.1⟩
  open OMA.S_arxiv_2205_12814 in
  exact ⟨{
    toFun := fun c => ⟨rotate (OrderDual.ofDual c).1, hmem μ lam _ (OrderDual.ofDual c).2⟩
    invFun := fun c => OrderDual.toDual ⟨rotate c.1, hmem lam μ _ c.2⟩
    left_inv := fun c => by
      apply OrderDual.ofDual.injective
      apply Subtype.ext
      simp [OMA.rot_rot]
    right_inv := fun c => by
      apply Subtype.ext
      simp [OMA.rot_rot]
    map_rel_iff' := by
      intro a b
      change rotate (OrderDual.ofDual a).1 ≤ rotate (OrderDual.ofDual b).1 ↔
        (OrderDual.ofDual b).1 ≤ (OrderDual.ofDual a).1
      simp only [rotate, Prod.mk_le_mk, Fin.rev_le_rev]
      rfl }⟩
