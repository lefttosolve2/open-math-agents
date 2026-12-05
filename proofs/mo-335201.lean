import OMAStatements.S_mo_335201
open OMA.S_mo_335201
namespace OMAAux_S_mo_335201

theorem main_aux : ∀ (A B : Type) [AddGroup A] (s : B → A) (d₀ d₁ : A → B)
    (ba : A → A → A) (bb : B → B → B),
    (∀ y, s (d₀ y) = y) → (∀ y, s (d₁ y) = y) →
    (∀ x y, s (bb x y) = ba (s x) (s y)) →
    (∀ x y, ba (s x) y = s (bb x (d₀ y)) + s (bb x (d₁ y))) →
    ∀ a b, ba a b = 0  := by
  intro A B _ s d₀ d₁ ba bb h0 h1 hb h a b
  have key : ba a b = ba a b + ba a b := by
    have := h (d₀ a) b
    rw [hb, hb, h0, h0, h1] at this
    exact this
  exact left_eq_add.mp key
end OMAAux_S_mo_335201

theorem OMA.solution : type_of% @OMA.S_mo_335201.main := by exact @OMAAux_S_mo_335201.main_aux
