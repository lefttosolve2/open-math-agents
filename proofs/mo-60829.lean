import OMAStatements.S_mo_60829
import Mathlib

namespace OMA.P_mo_60829
open OMA.S_mo_60829

universe u
variable {V : Type u} [DecidableEq V] (E : Finset (V × V))

def toOpt {s : Finset (V × V)} {v : V} :
    Trail E s v → Option (Σ w : Outgoing s v, Trail E (s.erase (v, w.val)) w.val)
  | .stop _ => none
  | .step w hw t => some ⟨⟨w, hw⟩, t⟩

theorem toOpt_inj (s : Finset (V × V)) (v : V) : Function.Injective (toOpt E (s := s) (v := v)) := by
  intro a b h
  cases a with
  | stop ha =>
    cases b with
    | stop hb => rfl
    | step w hw t => simp [toOpt] at h
  | step w hw t =>
    cases b with
    | stop hb => simp [toOpt] at h
    | step w' hw' t' =>
      simp only [toOpt, Option.some.injEq, Sigma.mk.inj_iff, Subtype.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [eq_of_heq h]

theorem fin [Finite V] : ∀ n : ℕ, ∀ s : Finset (V × V), s.card = n → ∀ v : V, Finite (Trail E s v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs v
    have hf : ∀ w : Outgoing s v, Finite (Trail E (s.erase (v, w.val)) w.val) := fun w =>
      ih _ (by rw [← hs]; exact Finset.card_erase_lt_of_mem w.2) _ rfl _
    have : Finite (Option (Σ w : Outgoing s v, Trail E (s.erase (v, w.val)) w.val)) := by
      haveI : Finite (Outgoing s v) := Subtype.finite
      infer_instance
    exact Finite.of_injective _ (toOpt_inj E s v)

def toSig {s : Finset (V × V)} {v : V} (hn : ¬ ∀ w, (v, w) ∉ E) :
    Trail E s v → (Σ w : Outgoing s v, Trail E (s.erase (v, w.val)) w.val)
  | .stop h => absurd h hn
  | .step w hw t => ⟨⟨w, hw⟩, t⟩

def eqv {s : Finset (V × V)} {v : V} (hn : ¬ ∀ w, (v, w) ∉ E) :
    Trail E s v ≃ (Σ w : Outgoing s v, Trail E (s.erase (v, w.val)) w.val) where
  toFun := toSig E hn
  invFun := fun p => Trail.step p.1.val p.1.2 p.2
  left_inv := by
    intro t
    cases t with
    | stop h => exact absurd h hn
    | step w hw t => rfl
  right_inv := by
    rintro ⟨⟨w, hw⟩, t⟩
    rfl

end OMA.P_mo_60829

theorem OMA.solution : type_of% @OMA.S_mo_60829.main := by
  intro V _ _ E
  refine ⟨?_, by rw [Finset.card_powerset]⟩
  intro s hs v
  have hfin := OMA.P_mo_60829.fin E _ s rfl v
  refine ⟨hfin, ?_⟩
  split_ifs with hsink
  · rw [Nat.card_eq_one_iff_exists]
    refine ⟨OMA.S_mo_60829.Trail.stop hsink, ?_⟩
    intro y
    cases y with
    | stop h => rfl
    | step w hw t => exact absurd (hs hw) (hsink w)
  · rw [Nat.card_congr (OMA.P_mo_60829.eqv E hsink)]
    have hf : ∀ w : OMA.S_mo_60829.Outgoing s v,
        Finite (OMA.S_mo_60829.Trail E (s.erase (v, w.val)) w.val) := fun w =>
      OMA.P_mo_60829.fin E _ _ rfl _
    rw [Nat.card_sigma]
