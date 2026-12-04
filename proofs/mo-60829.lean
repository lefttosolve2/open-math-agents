import OMAStatements.S_mo_60829

-- Problem: mo-60829
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_60829.main := by
  intro V _ _ E
  have e : ∀ (s : Finset (V × V)) (v : V), OMA.S_mo_60829.Trail E s v ≃
      (PLift (∀ w, (v, w) ∉ E) ⊕ Σ w : OMA.S_mo_60829.Outgoing s v, OMA.S_mo_60829.Trail E (s.erase (v, w.val)) w.val) :=
    fun s v =>
    { toFun := fun t => match t with
        | .stop h => Sum.inl ⟨h⟩
        | .step w hw t' => Sum.inr ⟨⟨w, hw⟩, t'⟩
      invFun := fun x => match x with
        | Sum.inl h => .stop h.down
        | Sum.inr p => .step p.1.1 p.1.2 p.2
      left_inv := fun t => by cases t <;> rfl
      right_inv := fun x => by rcases x with h | p <;> rfl }
  have fin : ∀ (n : ℕ) (s : Finset (V × V)) (v : V), s.card ≤ n → Finite (OMA.S_mo_60829.Trail E s v) := by
    intro n
    induction n with
    | zero =>
      intro s v hs
      have hs0 : s = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hs)
      have : ∀ w : OMA.S_mo_60829.Outgoing s v, Finite (OMA.S_mo_60829.Trail E (s.erase (v, w.val)) w.val) := fun w => by
        exfalso
        have h1 : (v, w.val) ∈ s := w.2
        have h2 : (v, w.val) ∈ (∅ : Finset (V × V)) := hs0 ▸ h1
        simp at h2
      exact Finite.of_equiv _ (e s v).symm
    | succ n ih =>
      intro s v hs
      have : ∀ w : OMA.S_mo_60829.Outgoing s v, Finite (OMA.S_mo_60829.Trail E (s.erase (v, w.val)) w.val) := fun w =>
        ih _ _ (by rw [Finset.card_erase_of_mem w.2]; omega)
      exact Finite.of_equiv _ (e s v).symm
  have : ∀ (s : Finset (V × V)) (v : V), Finite (OMA.S_mo_60829.Trail E s v) := fun s v => fin _ s v le_rfl
  refine ⟨fun s hs v => ⟨fin _ s v le_rfl, ?_⟩, by rw [Finset.card_powerset]⟩
  split_ifs with h
  · rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun t t' => ?_⟩, ⟨.stop h⟩⟩
    cases t with
    | stop h1 =>
      cases t' with
      | stop h2 => rfl
      | step w hw _ => exact absurd (hs hw) (h w)
    | step w hw _ => exact absurd (hs hw) (h w)
  · have : IsEmpty (PLift (∀ w, (v, w) ∉ E)) := ⟨fun p => h p.down⟩
    rw [Nat.card_congr (e s v), Nat.card_sum, Nat.card_of_isEmpty, zero_add, Nat.card_sigma]
