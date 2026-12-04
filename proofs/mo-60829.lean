import OMAStatements.S_mo_60829

open OMA.S_mo_60829

namespace OMA.P_mo_60829

def trailEquiv {V : Type*} [DecidableEq V] (E : Finset (V × V)) (s : Finset (V × V)) (v : V) :
    Trail E s v ≃
      (PLift (∀ w, (v, w) ∉ E) ⊕ Σ w : Outgoing s v, Trail E (s.erase (v, w.val)) w.val) where
  toFun t := match t with
    | .stop h => Sum.inl ⟨h⟩
    | .step w hw t => Sum.inr ⟨⟨w, hw⟩, t⟩
  invFun x := match x with
    | Sum.inl ⟨h⟩ => .stop h
    | Sum.inr ⟨⟨w, hw⟩, t⟩ => .step w hw t
  left_inv t := by cases t <;> rfl
  right_inv x := by
    rcases x with ⟨h⟩ | ⟨⟨w, hw⟩, t⟩ <;> rfl

theorem finite_trail {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) :
    ∀ (n : ℕ) (s : Finset (V × V)) (v : V), s.card = n → Finite (Trail E s v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s v hs
    have : ∀ w : Outgoing s v, Finite (Trail E (s.erase (v, w.val)) w.val) := fun w =>
      ih _ (by rw [← hs]; exact Finset.card_erase_lt_of_mem w.2) _ _ rfl
    exact Finite.of_equiv _ (trailEquiv E s v).symm

end OMA.P_mo_60829

open OMA.P_mo_60829 in
theorem OMA.solution : type_of% @OMA.S_mo_60829.main := by
  intro V _ _ E
  refine ⟨fun s hs v => ?_, by rw [Finset.card_powerset]⟩
  have hf : ∀ (s : Finset (V × V)) (v : V), Finite (Trail E s v) :=
    fun s v => finite_trail E _ s v rfl
  refine ⟨hf s v, ?_⟩
  have hcard : Nat.card (Trail E s v) = Nat.card (PLift (∀ w, (v, w) ∉ E)) +
      ∑ w : Outgoing s v, Nat.card (Trail E (s.erase (v, w.val)) w.val) := by
    rw [Nat.card_congr (trailEquiv E s v), Nat.card_sum, Nat.card_sigma]
  split_ifs with h
  · rw [hcard]
    have : IsEmpty (Outgoing s v) := ⟨fun w => h w.1 (hs w.2)⟩
    have : Unique (PLift (∀ w, (v, w) ∉ E)) := ⟨⟨⟨h⟩⟩, fun _ => Subsingleton.elim _ _⟩
    rw [Nat.card_unique]
    simp
  · rw [hcard]
    have : IsEmpty (PLift (∀ w, (v, w) ∉ E)) := ⟨fun x => h x.down⟩
    rw [Nat.card_of_isEmpty, zero_add]
