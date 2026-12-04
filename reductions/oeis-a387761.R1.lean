import OMAStatements.S_oeis_a387761

/-!
Split the biconditional characterization in OEIS A387761 into forward (H1) and backward (H2) directions.
-/

namespace OMA.R_oeis_a387761_R1

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → OMA.S_oeis_a387761.InA387760 k ∧ OMA.S_oeis_a387761.InA387761 k → k = 1 ∨ k = 7

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → (k = 1 ∨ k = 7) → OMA.S_oeis_a387761.InA387760 k ∧ OMA.S_oeis_a387761.InA387761 k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387761.main := by
  intro h1 h2 k hk
  exact ⟨h1 k hk, h2 k hk⟩

end OMA.R_oeis_a387761_R1
