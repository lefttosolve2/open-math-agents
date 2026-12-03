import OMAStatements.S_mo_121390

theorem OMA.solution : type_of% @OMA.S_mo_121390.main := by
  classical
  intro m n C b
  constructor
  · rintro ⟨x, hx⟩ i hi
    obtain ⟨j, hj, hxj⟩ := (hx i).mpr hi
    refine ⟨j, hj, fun k hk => ?_⟩
    cases hC : C k j with
    | false => rfl
    | true => have := (hx k).mp ⟨j, hC, hxj⟩
              simp [hk] at this
  · intro h
    let x : Fin n → Bool := fun j => decide (∀ k, b k = false → C k j = false)
    refine ⟨x, fun i => ⟨?_, ?_⟩⟩
    · rintro ⟨j, hC, hx⟩
      have hj : ∀ k, b k = false → C k j = false := of_decide_eq_true hx
      cases hi : b i with
      | false => have hfalse := hj i hi
                 simp [hC] at hfalse
      | true => rfl
    · intro hi
      obtain ⟨j, hC, hj⟩ := h i hi
      exact ⟨j, hC, decide_eq_true hj⟩
