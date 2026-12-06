import OMAStatements.S_mo_60829

open OMA.S_mo_60829
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_60829.main := by
  intro V _ _ E
  classical
  constructor
  · intro s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro hs v
      by_cases h : ∀ w, (v, w) ∉ E
      · rw [if_pos h]
        let e : Trail E s v ≃ Unit :=
          { toFun := fun _ => ()
            invFun := fun _ => Trail.stop h
            left_inv := by
              intro t
              cases t with
              | stop _ => rfl
              | step w hw _ => exact (h w (hs hw)).elim
            right_inv := fun _ => Subsingleton.elim _ _ }
        exact ⟨Finite.of_equiv _ e.symm, by simpa using Nat.card_congr e⟩
      · rw [if_neg h]
        let e : Trail E s v ≃ (Σ w : Outgoing s v, Trail E (s.erase (v, w.val)) w.val) :=
          { toFun := fun t =>
              match t with
              | .stop ht => (h ht).elim
              | .step w hw u => ⟨⟨w, hw⟩, u⟩
            invFun := fun ⟨w, u⟩ => Trail.step w.val w.property u
            left_inv := by
              intro t
              cases t with
              | stop ht => exact (h ht).elim
              | step _ _ _ => rfl
            right_inv := by rintro ⟨⟨w, hw⟩, u⟩; rfl }
        have (w : Outgoing s v) : Finite (Trail E (s.erase (v, w.val)) w.val) :=
          (ih _ (Finset.erase_ssubset w.property) ((Finset.erase_subset _ _).trans hs) _).1
        refine ⟨Finite.of_equiv _ e.symm, (Nat.card_congr e).trans ?_⟩
        rw [Nat.card_sigma]
  · rw [Finset.card_powerset]
