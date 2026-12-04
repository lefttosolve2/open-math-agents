import Mathlib

/-!
# A minimal self-similar structure with a fixed point in its critical set

Source: https://mathoverflow.net/questions/231625
Credit: @futurum-dev

Can the critical set of a minimal self-similar structure contain a fixed
point of one of its defining maps? The critical set is the union of the
pairwise intersections of distinct first-level cells.

The answer is yes. Minimality is Kigami's closed-set characterization:
no proper closed subset of the address space still maps onto the attractor.
The number of symbols is finite, and prefixing a symbol acts on addresses.
-/

namespace OMA.S_mo_231625

def prepend {S : Type} (i : S) (a : ℕ → S) : ℕ → S
  | 0 => i
  | m + 1 => a m

theorem main : ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K)
    (n : ℕ) (F : Fin n → K → K) (π : (ℕ → Fin n) → K),
    Continuous π ∧ Function.Surjective π ∧
    (∀ i, Continuous (F i) ∧ Function.Injective (F i)) ∧
    (∀ i a, π (prepend i a) = F i (π a)) ∧
    (∀ A : Set (ℕ → Fin n), IsClosed A → π '' A = Set.univ → A = Set.univ) ∧
    ∃ (x : K) (i j k : Fin n), F i x = x ∧ j ≠ k ∧
      x ∈ Set.range (F j) ∧ x ∈ Set.range (F k) := by
  sorry

end OMA.S_mo_231625
