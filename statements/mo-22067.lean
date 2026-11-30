import Mathlib

/-!
# Contact conformations of short square-lattice walks

https://mathoverflow.net/questions/22067

The question groups self-avoiding walks by their entire set of nonconsecutive
nearest-neighbor pairs. Using its convention that length counts visited sites,
the five-site case has three conformations as in Douglas S. Stones's answer
when the empty contact set is included. The six-site case has eight.
-/

namespace OMA.S_mo_22067

abbrev Point := ℤ × ℤ

def move (p : Point) (d : Fin 4) : Point :=
  if d = 0 then (p.1 + 1, p.2)
  else if d = 1 then (p.1 - 1, p.2)
  else if d = 2 then (p.1, p.2 + 1)
  else (p.1, p.2 - 1)

def adjacent (p q : Point) : Prop :=
  ∃ d : Fin 4, move p d = q

instance (p q : Point) : Decidable (adjacent p q) :=
  inferInstanceAs (Decidable (∃ d : Fin 4, move p d = q))

def isWalk {n : ℕ} (p : Fin n → Point) : Prop :=
  (∀ i, i.val = 0 → p i = (0, 0)) ∧ Function.Injective p ∧
    ∀ i j, j.val = i.val + 1 → adjacent (p i) (p j)

def contacts {n : ℕ} (p : Fin n → Point) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ij => ij.1.val + 1 < ij.2.val ∧ adjacent (p ij.1) (p ij.2)

def conformations (n : ℕ) : Set (Finset (Fin n × Fin n)) :=
  {c | ∃ p : Fin n → Point, isWalk p ∧ contacts p = c}

theorem main : (conformations 5).ncard = 3 ∧ (conformations 6).ncard = 8 := by
  sorry

end OMA.S_mo_22067
