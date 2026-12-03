import OMAStatements.S_mo_121390

namespace D8Boolean
lemma whole : ∀ (m n : ℕ) (C : Fin m → Fin n → Bool) (b : Fin m → Bool),
    (∃ x : Fin n → Bool,∀ i,(∃ j,C i j=true ∧ x j=true) ↔ b i=true) ↔
    (∀ i,b i=true → ∃ j,C i j=true ∧ ∀ k,b k=false → C k j=false) := by
  intro m n C b
  constructor
  · rintro ⟨x,hx⟩ i hi
    obtain ⟨j,hij,hxj⟩ := (hx i).mpr hi
    refine ⟨j,hij,?_⟩
    intro k hk
    cases hkj : C k j
    · rfl
    · have hh := (hx k).mp ⟨j,hkj,hxj⟩
      rw [hk] at hh
      contradiction
  · intro h
    let x : Fin n → Bool := fun j => decide (∀ k,b k=false → C k j=false)
    refine ⟨x,?_⟩
    intro i
    constructor
    · rintro ⟨j,hij,hxj⟩
      have hj : ∀ k,b k=false → C k j=false := of_decide_eq_true hxj
      cases hbi : b i
      · have hh := hj i hbi
        rw [hij] at hh
        contradiction
      · rfl
    · intro hi
      obtain ⟨j,hij,hj⟩ := h i hi
      exact ⟨j,hij,by exact decide_eq_true hj⟩
end D8Boolean

theorem OMA.solution : type_of% @OMA.S_mo_121390.main := D8Boolean.whole
