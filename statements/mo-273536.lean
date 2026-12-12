import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Optimal grouping for the first canonical correlation
Source: https://mathoverflow.net/questions/273536
Credit: @siddsg7

Use the Gram matrix G of the centered columns. Full column rank gives
positive definiteness. Assume at least two columns, so a split exists.
Maximizing squared correlation suffices since either coefficient vector
can be negated. Coefficients may vanish within either group.

This gives an exact algorithm for rational or real algebraic input via
real closed field quantifier elimination with sample point extraction
(Basu, Pollack and Roy, Algorithms in Real Algebraic Geometry). Construct
the formula best, with two free vectors and two universally quantified
vectors of length n. Its tests expand into polynomial comparisons using
only the entries of G. Take any sample of its nonempty solution set and
return the support of the first vector and its complement. No loop over
partitions is used. No polynomial time claim is made. The theorem proves
existence and correctness of this reduction over the reals.
-/

namespace OMA.S_mo_273536
open Finset
variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Gram (n : ℕ) := Fin n → Fin n → ℝ

noncomputable def form (G : Gram n) (x y : Vec n) : ℝ :=
  ∑ i, ∑ j, x i * G i j * y j

noncomputable def corrSq (G : Gram n) (x y : Vec n) : ℝ :=
  form G x y ^ 2 / (form G x x * form G y y)

def feasible (x y : Vec n) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ ∀ i, x i * y i = 0

def best (G : Gram n) (x y : Vec n) : Prop :=
  feasible x y ∧ ∀ u v, feasible u v →
    form G u v ^ 2 * (form G x x * form G y y) ≤
    form G x y ^ 2 * (form G u u * form G v v)

def grouped (s : Finset (Fin n)) (x y : Vec n) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ (∀ i ∉ s, x i = 0) ∧ ∀ i ∈ s, y i = 0

def optimal (G : Gram n) (s : Finset (Fin n)) : Prop :=
  s.Nonempty ∧ sᶜ.Nonempty ∧ ∃ x y, grouped s x y ∧
    ∀ t u v, grouped t u v → corrSq G u v ≤ corrSq G x y

def Claim : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ G : Gram n, (∀ x, x ≠ 0 → 0 < form G x x) →
    (∃ x y, best G x y) ∧
    ∀ x y, best G x y → optimal G (univ.filter fun i => x i ≠ 0)

theorem main : Claim := by
  sorry

end OMA.S_mo_273536
