import FormalConjectures.GreensOpenProblems.«22»

theorem OMA.solution : type_of% @Green22.green_22.variants.lower_nine := λ r hr N hN => by
  have ⟨x, y, hx, hy, _, hprod, _⟩ := hN (λ _ => ⟨0, by omega⟩)
  exact (Nat.mul_le_mul hx hy).trans (Finset.mem_Icc.1 hprod).2
