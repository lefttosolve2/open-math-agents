import Mathlib

/-!
# Time to generate a filled-in sub-checkered board

Source: https://mathoverflow.net/questions/202089

Represent the occupied cells of each column by its set of rows. The exact
threshold is one plus the maximum total occupancy among column assignments
in which each set of s rows belongs to fewer than t columns. Double counting
also gives a binomial-count certificate for the presence of a rectangle.
-/

namespace OMA.S_mo_202089

open Finset

def occupied {m n : ℕ} (B : Fin n → Finset (Fin m)) : ℕ := ∑ j, (B j).card

def excludes {m n : ℕ} (s t : ℕ) (B : Fin n → Finset (Fin m)) : Prop :=
  ∀ R : Finset (Fin m), R.card = s → (univ.filter fun j => R ⊆ B j).card < t

instance {m n : ℕ} (s t : ℕ) (B : Fin n → Finset (Fin m)) :
    Decidable (excludes s t B) :=
  inferInstanceAs (Decidable (∀ R : Finset (Fin m), R.card = s →
    (univ.filter fun j => R ⊆ B j).card < t))

def threshold (m n s t : ℕ) : ℕ :=
  ((univ : Finset (Fin n → Finset (Fin m))).filter (excludes s t)).sup occupied + 1

def contains {m n : ℕ} (s t : ℕ) (B : Fin n → Finset (Fin m)) : Prop :=
  ∃ (R : Finset (Fin m)) (C : Finset (Fin n)), R.card = s ∧ C.card = t ∧
    ∀ j ∈ C, R ⊆ B j

theorem main : ∀ (m n s t : ℕ), 0 < s → 0 < t →
    (∀ k : ℕ, (∀ B : Fin n → Finset (Fin m), k ≤ occupied B → contains s t B)
      ↔ threshold m n s t ≤ k) ∧
    (∀ B : Fin n → Finset (Fin m),
      m.choose s * (t - 1) < ∑ j, (B j).card.choose s → contains s t B) := by
  sorry

end OMA.S_mo_202089
