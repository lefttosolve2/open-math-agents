import OMAStatements.S_mo_335201

namespace OMA.P_mo_335201

open OMA.S_mo_335201

theorem solution : ∀ (A B : Type) [AddGroup A] (s : B → A) (d₀ d₁ : A → B)
    (ba : A → A → A) (bb : B → B → B),
    (∀ y, s (d₀ y) = y) → (∀ y, s (d₁ y) = y) →
    (∀ x y, s (bb x y) = ba (s x) (s y)) →
    (∀ x y, ba (s x) y = s (bb x (d₀ y)) + s (bb x (d₁ y))) →
    ∀ a b, ba a b = 0 := by
  intro A B _ s d₀ d₁ ba bb hd0 hd1 hbb hsum a b
  have h := hsum (d₀ a) b
  rw [hd0, hbb, hbb, hd0, hd0, hd1] at h
  have h0 : ba a b + 0 = ba a b + ba a b := by rw [add_zero]; exact h
  exact (add_left_cancel h0).symm

end OMA.P_mo_335201

theorem OMA.solution : type_of% @OMA.S_mo_335201.main := OMA.P_mo_335201.solution
