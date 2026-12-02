import OMAStatements.S_mo_43201

-- Additivity in the first argument is the combination
-- -(cocycle at (a, b, c)) + (cocycle at (a, c, b)) - (cocycle at (c, a, b));
-- additivity in the second argument follows by antisymmetry.

theorem OMA.solution : type_of% @OMA.S_mo_43201.main := by
  intro G A _ _ f hf
  have left : ∀ a b c : G, f (a + b) c - f c (a + b) = (f a c - f c a) + (f b c - f c b) := by
    intro a b c
    have h1 := hf a b c
    have h2 := hf a c b
    have h3 := hf c a b
    rw [add_comm c b] at h2
    rw [add_comm c a] at h3
    have e : f (a + b) c - f c (a + b) - ((f a c - f c a) + (f b c - f c b)) =
        -((f a (b + c) + f b c) - (f (a + b) c + f a b)) +
          ((f a (b + c) + f c b) - (f (a + c) b + f a c)) -
          ((f c (a + b) + f a b) - (f (a + c) b + f c a)) := by
      abel
    rw [h1, h2, h3] at e
    simpa [sub_eq_zero] using e
  refine ⟨fun g => sub_self _, left, ?_⟩
  intro g h₁ h₂
  have := left h₁ h₂ g
  rw [← neg_sub (f (h₁ + h₂) g), this]
  abel
