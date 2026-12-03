import OMAStatements.S_mo_153627

namespace OMA.P_mo_153627

open OMA.S_mo_153627

theorem solution : ∀ {α : Type} (p : Poly α),
    ∃ q : Poly (Option α),
      (∀ v : Option α → ℕ, p (v ∘ some) = (v none : ℤ) ↔ q v = 0) ∧
      Dioph {v : Option α → ℕ | p (v ∘ some) = (v none : ℤ)} := by
  intro α p
  let q : Poly (Option α) := Poly.map some p - Poly.proj none
  have hiff : ∀ v : Option α → ℕ, p (v ∘ some) = (v none : ℤ) ↔ q v = 0 := fun v => by
    simp only [q, Poly.sub_apply, Poly.map_apply, Poly.proj_apply, sub_eq_zero]
  exact ⟨q, hiff, Dioph.of_no_dummies _ q hiff⟩

end OMA.P_mo_153627

theorem OMA.solution : type_of% @OMA.S_mo_153627.main := OMA.P_mo_153627.solution
