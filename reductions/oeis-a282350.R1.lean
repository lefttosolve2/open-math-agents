import OMAStatements.S_oeis_a282350

/-!
Split the three independent polyhedral-number additive conjectures of OEIS A282350:
Pollock's tetrahedral conjecture (5 terms), Pollock's octahedral conjecture (7 terms),
and the 15-icosahedral-number positivity conjecture.
-/

namespace OMA.R_oeis_a282350_R1

def H1 : Prop :=
  ∀ n : ℕ, ∃ f : Fin 5 → ℕ, n = ∑ i : Fin 5, OMA.S_oeis_a282350.tet (f i)

def H2 : Prop :=
  ∀ n : ℕ, ∃ f : Fin 7 → ℕ, n = ∑ i : Fin 7, OMA.S_oeis_a282350.octa (f i)

def H3 : Prop :=
  ∀ n : ℕ, 0 < OMA.S_oeis_a282350.a n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a282350.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a282350_R1
