import Mathlib

namespace OMA.S_mo_77949
open Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def inside (H : E → Finset V) (S : Finset V) := univ.filter fun e => H e ⊆ S

def closed (H : E → Finset V) (r : V ≃ E) (S : Finset V) : Prop :=
  ∀ x ∈ S, H (r x) ⊆ S

def reaches (H : E → Finset V) (r : V ≃ E) :=
  Relation.ReflTransGen (fun x y => y ∈ H (r x))

def realizes (H : E → Finset V) (a : V → E) := Function.Surjective a ∧ ∀ v, v ∈ H (a v)

def pinned (H : E → Finset V) (e : E) (u : V) (i : E) := if i=e then {u} else (H i).erase u

def minimalTight (H : E → Finset V) (S : Finset V) : Prop :=
  S.Nonempty ∧ (inside H S).card=S.card ∧
  ∀ T ⊆ S, T.Nonempty → (inside H T).card=T.card → T=S
/-- The entire reachability order is intrinsic to a perfectly matchable indexed
incidence structure. For merged edges an intrinsic Hall obstruction determines
every possible choice of edge at each vertex across all realizations. -/
theorem main : ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : E → Finset V),
    (∀ (r : V ≃ E), (∀ v, v ∈ H (r v)) → ∀ u v, reaches H r u v ↔
      ∀ S : Finset V, (inside H S).card=S.card → u∈S → v∈S) ∧
    (∀ (r s : V ≃ E), (∀ v, v ∈ H (r v)) → (∀ v, v ∈ H (s v)) →
      reaches H r = reaches H s) ∧
    (∀ (r : V ≃ E), (∀ v, v ∈ H (r v)) → ∀ S,
      minimalTight H S ↔ S.Nonempty ∧ closed H r S ∧ ∀ u∈S, ∀ v∈S, reaches H r u v) ∧
    (∀ (e : E) (u : V), (∀ v, ∃ i, v ∈ H i) →
      (∀ T : Finset E, T.card ≤ (T.biUnion H).card) →
      ((∃ a : V → E, realizes H a ∧ a u=e) ↔ u ∈ H e ∧
        ∀ T : Finset E, (T.biUnion H).card=T.card → u∈T.biUnion H → e∈T)) := by
  sorry
end OMA.S_mo_77949
