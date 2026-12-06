import Mathlib
/-! # Coherent trees: Is this result of Todorcevic correct?
https://mathoverflow.net/questions/145135

Graph coding construction of Proof 1, starting with the standard sequence of coherent injections.
-/
namespace OMA.S_mo_145135
abbrev W := Set.Iio (Ordinal.omega 1 : Ordinal.{0})
abbrev X := W × ℕ
def D (a : W) : Set X := {p | p.1 < a}
def J (s : Set X) : Prop := ∃ a, s ⊆ D a
def GoodIdeal : Prop := (∀ s, J s → s.Countable) ∧ (∀ s : Set X, s.Finite → J s) ∧
  (∀ s t, s ⊆ t → J t → J s) ∧ (∀ s t, J s → J t → J (s ∪ t)) ∧
  ∀ u : ℕ → Set X, (∀ n, J (u n)) → ∃ s, J s ∧ ∀ n, (u n \ s).Finite
theorem main : ∀ (e : W → W → ℕ), (∀ a, Set.InjOn (e a) (Set.Iio a)) →
    (∀ a b : W, a ≤ b → {i : W | i < a ∧ e a i ≠ e b i}.Finite) →
    GoodIdeal ∧ ∃ f : Set X → X → Fin 2,
      (∀ s t, J s → J t → {p | p ∈ s ∩ t ∧ f s p ≠ f t p}.Finite) ∧
      (¬ ∃ d : Set X, ¬ d.Countable ∧ ∀ s, J s → ∀ k, {p | p ∈ d ∩ s ∧ f s p = k}.Finite) ∧
      ¬ ∃ g : X → ℕ, ∀ s, J s → {p | p ∈ s ∧ g p ≠ (f s p : ℕ)}.Finite := by sorry
end OMA.S_mo_145135
