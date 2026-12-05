import OMAStatements.S_mo_60829
import Mathlib

universe u

open OMA.S_mo_60829 in
theorem OMA.aux_inj {V : Type u} [DecidableEq V] (E : Finset (V × V)) (s : Finset (V × V)) (v : V) :
    ∃ f : Trail E s v → Option (Σ w : Outgoing s v, Trail E (s.erase (v, w.val)) w.val),
      Function.Injective f := by
  refine ⟨fun t => match t with
    | .stop _ => none
    | .step w hw t' => some ⟨⟨w, hw⟩, t'⟩, ?_⟩
  intro a b hab
  cases a with
  | stop ha =>
    cases b with
    | stop hb => rfl
    | step w hw t' => simp at hab
  | step w hw t' =>
    cases b with
    | stop hb => simp at hab
    | step w2 hw2 t2 =>
      simp only [Option.some.injEq, Sigma.mk.injEq, Subtype.mk.injEq] at hab
      obtain ⟨h1, h2⟩ := hab
      subst h1
      simp only [heq_eq_eq] at h2
      subst h2
      rfl

open OMA.S_mo_60829 in
theorem OMA.aux_fin {V : Type u} [Fintype V] [DecidableEq V] (E : Finset (V × V)) :
    ∀ (n : ℕ) (s : Finset (V × V)), s.card = n → ∀ v, Finite (Trail E s v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs v
    haveI : ∀ w : Outgoing s v, Finite (Trail E (s.erase (v, w.val)) w.val) :=
      fun w => ih _ (by rw [← hs]; exact Finset.card_erase_lt_of_mem w.2) _ rfl _
    obtain ⟨f, hf⟩ := OMA.aux_inj E s v
    exact Finite.of_injective f hf

open OMA.S_mo_60829 in
theorem OMA.aux_equiv {V : Type u} [DecidableEq V] (E : Finset (V × V)) (s : Finset (V × V)) (v : V)
    (hv : ¬ ∀ w, (v, w) ∉ E) :
    Nonempty (Trail E s v ≃ Σ w : Outgoing s v, Trail E (s.erase (v, w.val)) w.val) := by
  refine ⟨⟨fun t => match t with
    | .stop h => absurd h hv
    | .step w hw t' => ⟨⟨w, hw⟩, t'⟩, fun p => .step p.1.1 p.1.2 p.2, ?_, ?_⟩⟩
  · intro t
    cases t with
    | stop h => exact absurd h hv
    | step w hw t' => rfl
  · rintro ⟨⟨w, hw⟩, t⟩
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_60829.main := by
  intro V _ _ E
  refine ⟨?_, by rw [Finset.card_powerset]⟩
  intro s hs v
  refine ⟨OMA.aux_fin E s.card s rfl v, ?_⟩
  split_ifs with hv
  · rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨?_⟩, ⟨.stop hv⟩⟩
    intro a b
    cases a with
    | stop ha =>
      cases b with
      | stop hb => rfl
      | step w hw _ => exact absurd (hs hw) (hv w)
    | step w hw _ => exact absurd (hs hw) (hv w)
  · obtain ⟨e⟩ := OMA.aux_equiv E s v hv
    haveI : ∀ w : OMA.S_mo_60829.Outgoing s v,
        Finite (OMA.S_mo_60829.Trail E (s.erase (v, w.val)) w.val) :=
      fun w => OMA.aux_fin E _ _ rfl _
    rw [Nat.card_congr e, Nat.card_sigma]
