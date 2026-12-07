import OMAStatements.S_mo_436325

open OMA.S_mo_436325

theorem OMA.solution : type_of% @OMA.S_mo_436325.main := by
  intro n G _ _ ρ P Q x
  constructor
  · intro h y hy
    rcases hy with ⟨g, rfl⟩
    intro i
    have h0 := h (0 : Space n) (Set.mem_range_self g)
    have hP : MvPolynomial.eval (ρ g x) (P i) = 0 := by
      have := h0 i
      simpa using this
    let a : Space n := fun j => if j = i then 1 else 0
    have hai : a i = 1 := by simp [a]
    have h1 := h a (Set.mem_range_self g)
    have hQi : MvPolynomial.eval (ρ g x) (Q i) = 0 := by
      have := h1 i
      rw [hai, one_mul] at this
      rw [hP] at this
      exact this.symm
    exact ⟨hP, hQi⟩
  · intro h a y hy
    have hb := h hy
    intro i
    have := hb i
    rcases this with ⟨hP, hQ⟩
    simp [hP, hQ]
