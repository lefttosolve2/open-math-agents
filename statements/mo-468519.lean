import Mathlib

/-!
# Reconstructing a matroid from M/e and M\e
Source: https://mathoverflow.net/questions/468519
Oxley's Proposition 3.1.27 says that for an element e that is neither a loop nor a coloop of a
matroid M, the pair (M/e, M\e) determines M. The asker wants an explicit procedure that recovers M.
The claim below gives one: for e a non-loop and non-coloop, the bases of M are exactly the bases
of M\e together with the sets B + e for B a basis of M/e, and the circuits of M are the circuits of
M\e together with the sets C + e where C is a circuit of M/e that is independent in M\e.
Both lists are computed from the two minors alone, so they recover M.
-/

namespace OMA.S_mo_468519

theorem main : ∀ (α : Type) (M : Matroid α) (e : α), M.IsNonloop e → ¬ M.IsColoop e →
    (∀ B : Set α, M.IsBase B ↔
      (e ∉ B ∧ (M.delete {e}).IsBase B) ∨ (e ∈ B ∧ (M.contract {e}).IsBase (B \ {e}))) ∧
    (∀ C : Set α, M.IsCircuit C ↔
      (e ∉ C ∧ (M.delete {e}).IsCircuit C) ∨
        (e ∈ C ∧ (M.contract {e}).IsCircuit (C \ {e}) ∧ (M.delete {e}).Indep (C \ {e}))) := by
  sorry

end OMA.S_mo_468519
