import OMAStatements.S_mo_60829
import Mathlib

namespace OMA.X_mo_60829
open OMA.S_mo_60829
variable {V : Type*} [DecidableEq V] (E : Finset (V × V))

def toSig (s : Finset (V × V)) (v : V) (hv : ¬ ∀ w, (v, w) ∉ E) :
    Trail E s v ≃ Σ w : Outgoing s v, Trail E (s.erase (v, w.val)) w.val where
  toFun t := match t with
    | .stop h => absurd h hv
    | .step w hw t => ⟨⟨w, hw⟩, t⟩
  invFun p := .step p.1.val p.1.property p.2
  left_inv t := by
    cases t with
    | stop h => exact absurd h hv
    | step w hw t => rfl
  right_inv p := by rfl

def toUnit (s : Finset (V × V)) (hs : s ⊆ E) (v : V) (hv : ∀ w, (v, w) ∉ E) :
    Trail E s v ≃ Unit where
  toFun _ := ()
  invFun _ := .stop hv
  left_inv t := by
    cases t with
    | stop h => rfl
    | step w hw t => exact absurd (hs hw) (hv w)
  right_inv _ := rfl

theorem fin [Fintype V] : ∀ n, ∀ s : Finset (V × V), s.card = n → s ⊆ E → ∀ v, Finite (Trail E s v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn hs v
    by_cases hv : ∀ w, (v, w) ∉ E
    · exact Finite.of_equiv _ (toUnit E s hs v hv).symm
    · have : ∀ w : Outgoing s v, Finite (Trail E (s.erase (v, w.val)) w.val) := by
        intro w
        refine ih _ ?_ _ rfl ((Finset.erase_subset _ _).trans hs) _
        rw [← hn]; exact Finset.card_erase_lt_of_mem w.property
      exact Finite.of_equiv _ (toSig E s v hv).symm
end OMA.X_mo_60829

open OMA.S_mo_60829 in
theorem OMA.solution : type_of% @OMA.S_mo_60829.main := by
  intro V _ _ E
  refine ⟨fun s hs v => ⟨OMA.X_mo_60829.fin E _ s rfl hs v, ?_⟩, by rw [Finset.card_powerset]⟩
  split_ifs with hv
  · rw [Nat.card_congr (OMA.X_mo_60829.toUnit E s hs v hv)]; simp
  · have : ∀ w : Outgoing s v, Finite (Trail E (s.erase (v, w.val)) w.val) := fun w =>
      OMA.X_mo_60829.fin E _ _ rfl ((Finset.erase_subset _ _).trans hs) _
    rw [Nat.card_congr (OMA.X_mo_60829.toSig E s v hv), Nat.card_sigma]
