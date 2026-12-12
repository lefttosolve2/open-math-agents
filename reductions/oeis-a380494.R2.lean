import OMAStatements.S_oeis_a380494

namespace OMA.R_oeis_a380494_R2

open OMA.S_oeis_a380494

/-- `a` maps the positive indices into the positive integers. -/
def H1 : Prop := Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- `a` is injective on the positive indices. -/
def H2 : Prop := Set.InjOn a {n : ℕ | 1 ≤ n}

/-- `a` is surjective onto the positive integers. -/
def H3 : Prop := Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

theorem main : H1 → H2 → H3 → OMA.R_oeis_a380494_R1.H1 := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a380494_R2
