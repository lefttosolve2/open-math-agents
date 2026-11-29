import OMAStatements.S_mse_5129856

open OMA.S_mse_5129856

private def splitConfig (h : ℕ) :
    {c : Config h // collides c} ≃ ((Fin h → Bool) × Bool) ⊕ Bool where
  toFun z := if z.val.2.1 = z.val.2.2 then Sum.inl (z.val.1,z.val.2.1) else Sum.inr z.val.2.1
  invFun
    | Sum.inl (t,u) => ⟨(t,u,u), fun _ => rfl⟩
    | Sum.inr u => ⟨(fun _ => false,u,!u), by simp [collides, bit]⟩
  left_inv := by
    rintro ⟨⟨t,u,v⟩, hv⟩
    by_cases e : u = v
    · subst v
      simp
    · have he : Bool.not u = v := by cases u <;> cases v <;> simp_all
      have ht : t = fun _ => false := by
        funext i
        have hi := hv i
        cases hti : t i <;> cases u <;> cases v <;> simp_all [bit]
      subst t
      apply Subtype.ext
      simp [← he]
  right_inv := by
    intro v
    cases v with
    | inl x => rcases x with ⟨t,u⟩; simp
    | inr u => cases u <;> rfl

theorem OMA.solution : type_of% @OMA.S_mse_5129856.main := by
  intro h
  rw [count, ← Fintype.card_subtype]
  rw [Fintype.card_congr (splitConfig h)]
  simp