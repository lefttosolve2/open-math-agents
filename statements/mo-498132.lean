import Mathlib

/-!
# Symmetry and quantitative defects for fans

Source: https://mathoverflow.net/questions/498132 (cacha)
Credit: @asternberg

For any finite simplicial fan, use the complex K of ray sets of its
cones, including the empty set. No completeness assumption is made.
Write P(t) for the face enumerator by cardinality, and d for the maximum
cone dimension. The polynomial (q-1)^d P(1/(q-1)) is the reversed
h-polynomial. It counts the split torus orbits weighted by their point
counts for a d-dimensional ambient toric variety. An ambient space of
dimension m ≥ d adds a common factor (q-1)^(m-d). Palindromicity is
equality with the reciprocal polynomial. Testing away from 0 and 1
avoids division by zero and determines the polynomial identity.

For the fine Bergman fan of a finite loopless matroid of positive rank,
the simplicial complex is the complex of chains of nonempty proper flats.
We work in the equivalent language of finite geometric lattices. In an
interval [a,b], the dimension d is rank(b)-rank(a)-1. The geometric
axioms below say that every interval is atomistic and that adjoining an
atom not already present raises rank by one.

We test every interval by counting complements of its atoms. We also give
a simultaneous lower bound on the discrepancy. In every gap [x,y] of a
chain (include the two endpoints), select one relative atom and charge
one less than its number of complements in that gap. Sum these charges
over all chains with weight t^(chain length). The recursions below split
a nonempty chain at its last proper flat. They include the empty chain.
-/

namespace OMA.S_mo_498132
open scoped Classical

def orbit (d : ℕ) (P : ℚ → ℚ) (q : ℚ) := (q-1)^d * P ((q-1)⁻¹)
def symmetric (d : ℕ) (P : ℚ → ℚ) : Prop :=
  ∀ q : ℚ, q ≠ 0 → q ≠ 1 → orbit d P q = q^d * orbit d P q⁻¹

def facePoly {V : Type} (K : Finset (Finset V)) (t : ℚ) := ∑ F ∈ K, t^F.card
noncomputable def linkWeight {V : Type} (K : Finset (Finset V)) (d : ℕ) (F : Finset V) : ℚ :=
  (-1:ℚ)^d * ∑ B ∈ K, if F ⊆ B then (-1:ℚ)^B.card else 0

variable {L : Type} [Lattice L] [Fintype L]

def atom (a b p : L) : Prop := a ⋖ p ∧ p ≤ b

def geometric (r : L → ℕ) : Prop := StrictMono r ∧
  (∀ a x b : L, a ≤ x → x < b → ∃ p, atom a b p ∧ ¬ p ≤ x) ∧
  (∀ a x p : L, a ≤ x → a ⋖ p → ¬ p ≤ x → r (x ⊔ p) = r x + 1)

noncomputable def inside (a b : L) : Finset L := Finset.univ.filter fun x => a < x ∧ x < b

noncomputable def complements (a b p : L) : Finset L :=
  Finset.univ.filter fun z => a ≤ z ∧ z < b ∧ z ⊔ p = b

def thin (a b : L) : Prop :=
  ∀ x y p, a ≤ x → x < y → y ≤ b → atom x y p → (complements x y p).card = 1

noncomputable def chainsAux (t : ℚ) (a : L) : ℕ → L → ℚ
  | 0, _ => 1
  | n+1, b => 1 + t * ∑ z ∈ inside a b, chainsAux t a n z

noncomputable def chains (r : L → ℕ) (a b : L) (t : ℚ) := chainsAux t a (r b) b

def selector (s : L → L → L) : Prop := ∀ x y, x < y → atom x y (s x y)

noncomputable def cost (s : L → L → L) (x y : L) : ℚ :=
  ((complements x y (s x y)).card : ℚ) - 1

noncomputable def chargeAux (s : L → L → L) (r : L → ℕ) (t : ℚ) (a : L) : ℕ → L → ℚ
  | 0, b => cost s a b
  | n+1, b => cost s a b + t * ∑ z ∈ inside a b,
      (chargeAux s r t a n z + chains r a z t * cost s z b)

noncomputable def charge (s : L → L → L) (r : L → ℕ) (a b : L) (t : ℚ) :=
  chargeAux s r t a (r b) b

noncomputable def defect (r : L → ℕ) (a b : L) (t : ℚ) :=
  (-1:ℚ)^(r b - r a - 1) * chains r a b (-1-t) - chains r a b t

theorem main :
    (∀ {V : Type} (K : Finset (Finset V)) (d : ℕ),
      (∀ B ∈ K, ∀ F, F ⊆ B → F ∈ K) → (∀ B ∈ K, B.card ≤ d) →
      (∀ q : ℚ, q ≠ 1 → orbit d (facePoly K) q = ∑ B ∈ K, (q-1)^(d-B.card)) ∧
      (symmetric d (facePoly K) ↔ ∀ t : ℚ, t ≠ 0 → t ≠ -1 →
        (∑ F ∈ K, (linkWeight K d F - 1) * t^F.card) = 0)) ∧
    (∀ {P : Type} [Lattice P] [Fintype P] (r : P → ℕ), geometric r →
      ∀ a b, a < b →
        (symmetric (r b-r a-1) (chains r a b) ↔ thin a b) ∧
        (∀ t : ℚ, 0 < t → (defect r a b t = 0 ↔ thin a b)) ∧
        (∀ s, selector s → ∀ t : ℚ, 0 ≤ t →
          0 ≤ charge s r a b t ∧ charge s r a b t ≤ defect r a b t)) := by
  sorry

end OMA.S_mo_498132
