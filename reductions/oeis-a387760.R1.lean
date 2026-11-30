import OMAStatements.S_oeis_a387760

/-!
Split the twin-prime characterization set equality in OEIS A387760 into mutual inclusions H1 and H2.
-/

namespace OMA.R_oeis_a387760_R1

def H1 : Prop :=
  {k : ℕ | (64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime} ⊆ {1, 7}

def H2 : Prop :=
  {1, 7} ⊆ {k : ℕ | (64 * 3 ^ k - 1).Prime ∧ (64 * 3 ^ k + 1).Prime}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387760.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a387760_R1
