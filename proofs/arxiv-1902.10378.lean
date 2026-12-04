import OMAStatements.S_arxiv_1902_10378
import Mathlib

open OMA.S_arxiv_1902_10378

lemma sigmaSubtypeExt {α β : Type*} {P : α → β → Prop}
    {x y : Σ a : α, {b : β // P a b}}
    (ha : x.1 = y.1) (hb : x.2.1 = y.2.1) : x = y := by
  cases x with
  | mk a₁ s₁ =>
    cases y with
    | mk a₂ s₂ =>
      cases s₁ with
      | mk b₁ h₁ =>
        cases s₂ with
        | mk b₂ h₂ =>
          dsimp at ha hb
          subst ha
          subst hb
          rfl

def sigmaEquivArc {k : ℕ} {Arc Endpoint : Type*}
    (T : EndpointData k Arc Endpoint) (sign : Bool) :
    (Σ j : Fin (k + 1), {e : Endpoint // (T.ends.symm e).2 = sign ∧ T.boundary e = j}) ≃ Arc where
  toFun x := (T.ends.symm x.2.1).1
  invFun a := ⟨T.boundary (T.ends (a, sign)), ⟨T.ends (a, sign),
    ⟨congrArg Prod.snd (T.ends.symm_apply_apply (a, sign)), rfl⟩⟩⟩
  left_inv := by
    rintro ⟨j, ⟨e, hsign, hbound⟩⟩
    have hp : ((T.ends.symm e).1, sign) = T.ends.symm e := Prod.ext rfl hsign.symm
    have he : T.ends ((T.ends.symm e).1, sign) = e := by
      rw [hp, T.ends.apply_symm_apply]
    exact sigmaSubtypeExt ((congrArg T.boundary he).trans hbound) he
  right_inv a := congrArg Prod.fst (T.ends.symm_apply_apply (a, sign))

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_10378.main := by
  intro k Arc Endpoint hFin T
  classical
  have hcount : ∀ sign : Bool, colorCount T sign =
      Fintype.card (Σ j : Fin (k + 1),
        {e : Endpoint // (T.ends.symm e).2 = sign ∧ T.boundary e = j}) := by
    intro sign
    unfold colorCount
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.card_subtype]
  rw [hcount true, hcount false]
  exact Fintype.card_congr ((sigmaEquivArc T true).trans (sigmaEquivArc T false).symm)
