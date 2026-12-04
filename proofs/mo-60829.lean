import OMAStatements.S_mo_60829
import Mathlib

/-!
A trail from `v` is either `stop` (when `v` is a sink) or a first edge `(v, w)` of `s`
followed by a trail from `w` in `s` minus that edge. This gives an equivalence with a
sum type, from which finiteness follows by strong induction on the number of edges,
and the count follows from `Nat.card_sigma` (when `v` is not a sink) or from the
uniqueness of the `stop` trail (when it is). The second conjunct is `card_powerset`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_60829.main := by
  intro V _ _ E
  refine ⟨?_, by rw [Finset.card_powerset]⟩
  have eqv : ∀ (s : Finset (V × V)) (v : V),
      OMA.S_mo_60829.Trail E s v ≃
        {_u : Unit // ∀ w, (v, w) ∉ E} ⊕ (Σ w : OMA.S_mo_60829.Outgoing s v,
          OMA.S_mo_60829.Trail E (s.erase (v, w.val)) w.val) := fun s v =>
    { toFun := fun t => match t with
        | .stop h => Sum.inl ⟨(), h⟩
        | .step w hw t' => Sum.inr ⟨⟨w, hw⟩, t'⟩
      invFun := fun x => match x with
        | Sum.inl h => .stop h.2
        | Sum.inr ⟨w, t'⟩ => .step w.val w.property t'
      left_inv := fun t => by cases t <;> rfl
      right_inv := fun x => by rcases x with h | ⟨⟨w, hw⟩, t'⟩ <;> rfl }
  have fin : ∀ (n : ℕ) (s : Finset (V × V)), s.card = n → ∀ v,
      Finite (OMA.S_mo_60829.Trail E s v) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s hs v
      have : ∀ w : OMA.S_mo_60829.Outgoing s v,
          Finite (OMA.S_mo_60829.Trail E (s.erase (v, w.val)) w.val) := fun w =>
        ih _ (by rw [← hs]; exact Finset.card_erase_lt_of_mem w.property) _ rfl _
      exact Finite.of_equiv _ (eqv s v).symm
  intro s hsE v
  refine ⟨fin _ s rfl v, ?_⟩
  split_ifs with hv
  · have hsub : Subsingleton (OMA.S_mo_60829.Trail E s v) := ⟨fun a b => by
      cases a with
      | stop h =>
        cases b with
        | stop h' => rfl
        | step w hw t => exact absurd (hsE hw) (hv w)
      | step w hw t => exact absurd (hsE hw) (hv w)⟩
    exact Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨.stop hv⟩⟩
  · have : IsEmpty {_u : Unit // ∀ w, (v, w) ∉ E} := ⟨fun u => hv u.2⟩
    have : ∀ w : OMA.S_mo_60829.Outgoing s v,
        Finite (OMA.S_mo_60829.Trail E (s.erase (v, w.val)) w.val) := fun w =>
      fin _ _ rfl _
    rw [Nat.card_congr ((eqv s v).trans (Equiv.emptySum _ _)), Nat.card_sigma]
