import OMAStatements.S_mo_381972

open OMA.S_mo_381972 in
def OMA.p381972 (X Y : Type) : D (X × Y) ≃ ((D X × Y) ⊕ (X × D Y)) where
  toFun := fun z => if z.1 % 2 = 0 then Sum.inl ((z.1 / 2, z.2.1), z.2.2)
    else Sum.inr (z.2.1, (z.1 / 2, z.2.2))
  invFun := fun w => match w with
    | Sum.inl ((k, x), y) => (2 * k, (x, y))
    | Sum.inr (x, (k, y)) => (2 * k + 1, (x, y))
  left_inv := by
    rintro ⟨n, x, y⟩
    by_cases h : n % 2 = 0
    · simp only [h, if_true]
      refine Prod.ext ?_ rfl
      show 2 * (n / 2) = n
      omega
    · simp only [h, if_false]
      refine Prod.ext ?_ rfl
      show 2 * (n / 2) + 1 = n
      omega
  right_inv := by
    rintro (⟨⟨k, x⟩, y⟩ | ⟨x, k, y⟩)
    · have h1 : (2 * k) % 2 = 0 := by omega
      have h2 : (2 * k) / 2 = k := by omega
      simp only [h1, h2, if_true]
    · have h1 : ¬ (2 * k + 1) % 2 = 0 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp only [h1, h2, if_false]

theorem OMA.solution : type_of% @OMA.S_mo_381972.main := by
  refine ⟨fun X x => rfl, fun X Y Z f g x => rfl, ?_, ?_, ?_⟩
  · refine ⟨fun X Y => Equiv.prodSumDistrib ℕ X Y, ?_⟩
    rintro X Y X' Y' f g ⟨n, x | y⟩ <;> rfl
  · refine ⟨OMA.p381972, ?_⟩
    rintro X Y X' Y' f g ⟨n, x, y⟩
    by_cases h : n % 2 = 0
    · simp [OMA.p381972, OMA.S_mo_381972.dmap, h]
      rfl
    · simp [OMA.p381972, OMA.S_mo_381972.dmap, h]
      rfl
  · intro h
    obtain ⟨f, -, hf⟩ := h Bool
    have h1 := hf (fun _ => true) trivial
    have h2 := hf (fun _ => false) trivial
    have := congrFun (h1.trans h2.symm) ((0 : ℕ), PUnit.unit)
    simp at this
