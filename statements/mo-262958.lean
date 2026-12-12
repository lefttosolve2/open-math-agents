import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max

/-!
# An exact shortlist for rectangular transportation

Tom Solberg, MathOverflow 262958, https://mathoverflow.net/questions/262958

The question asks for an algorithm suited to a transportation LP with many more
destinations than origins. No specific running time, data distribution or cost
structure is stipulated. We use the balanced, uncapacitated minimization model,
with arbitrary nonnegative real margins and an arbitrary real cost table.
The example of 100 origins and 10000 destinations is illustrative.

Here is a quantitative version of an answer. Preprocess the costs and margins
once, then solve just the restricted LP. Subtract any row prices, and assign
each destination to a cheapest adjusted row, called its home. Compute the total
positive excess of supply over home load. For each ordered pair of distinct
rows, sort the positive demands of the first home by the extra cost of using the
second row, breaking ties by destination index. Stop as soon as cumulative
demand reaches the excess, or when the list runs out. Include the crossing item.
Keep the home arcs and just these extra arcs. Each destination occurs in at
most m-1 lists before truncation, so the preprocessing can use ordinary sorting.

The claim is exact even at ties and zero margins. The size estimate concerns
candidate variables before any LP solve. In particular, small imbalance can
make the number of extra variables independent of the long dimension. There
is no claim that the reduction is strict or that every instance runs faster.
-/

namespace OMA.S_mo_262958

open Finset

variable {m n : ℕ}

abbrev Table (m n : ℕ) := Fin m → Fin n → ℝ

def feasible (s : Fin m → ℝ) (d : Fin n → ℝ) (x : Table m n) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ i, ∑ j, x i j = s i) ∧ (∀ j, ∑ i, x i j = d j)

noncomputable def cost (c x : Table m n) : ℝ := ∑ i, ∑ j, c i j * x i j

noncomputable def load (d : Fin n → ℝ) (b : Fin n → Fin m) (i : Fin m) : ℝ :=
  ∑ j, if b j = i then d j else 0

noncomputable def excess (s : Fin m → ℝ) (d : Fin n → ℝ) (b : Fin n → Fin m) : ℝ :=
  ∑ i, max (s i - load d b i) 0

def earlier (c : Table m n) (i r : Fin m) (k j : Fin n) : Prop :=
  c r k - c i k < c r j - c i j ∨
    (c r k - c i k = c r j - c i j ∧ k < j)

noncomputable def before (c : Table m n) (d : Fin n → ℝ) (b : Fin n → Fin m)
    (i r : Fin m) (j : Fin n) : Finset (Fin n) :=
  open Classical in univ.filter fun k => b k = i ∧ 0 < d k ∧ earlier c i r k j

noncomputable def shortlist (c : Table m n) (s : Fin m → ℝ) (d : Fin n → ℝ)
    (b : Fin n → Fin m) (i r : Fin m) : Finset (Fin n) :=
  univ.filter fun j => b j = i ∧ 0 < d j ∧
    (∑ k ∈ before c d b i r j, d k) < excess s d b

def restricted (c : Table m n) (s : Fin m → ℝ) (d : Fin n → ℝ)
    (b : Fin n → Fin m) (x : Table m n) : Prop :=
  feasible s d x ∧ ∀ i j, 0 < x i j → i = b j ∨ j ∈ shortlist c s d b (b j) i

noncomputable def extras (c : Table m n) (s : Fin m → ℝ) (d : Fin n → ℝ)
    (b : Fin n → Fin m) : ℕ :=
  ∑ i, ∑ r ∈ univ.erase i, (shortlist c s d b i r).card

theorem main : ∀ (m n : ℕ) (c : Table m n) (s : Fin m → ℝ) (d : Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hd : ∀ j, 0 ≤ d j) (bal : ∑ i, s i = ∑ j, d j)
    (p : Fin m → ℝ) (b : Fin n → Fin m)
    (home : ∀ j r, c (b j) j - p (b j) ≤ c r j - p r),
    (∃ x, restricted c s d b x ∧ ∀ y, feasible s d y → cost c x ≤ cost c y) ∧
    (∀ (δ : ℝ) (K : ℕ), 0 < δ → (∀ j, 0 < d j → δ ≤ d j) →
      excess s d b ≤ K * δ → extras c s d b ≤ m * (m - 1) * K) := by
  sorry

end OMA.S_mo_262958
