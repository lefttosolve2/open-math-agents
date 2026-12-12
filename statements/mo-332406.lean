import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Fintype.Option

/-!
# Exponential half-space output with both input descriptions small

Source: https://mathoverflow.net/questions/332406
Credit: @siddsg7. Related desk work by @accorneroluca on inequality
input uses a cube and selectors. Here BOTH vertex and inequality input
are polynomial simultaneously, using a truncated product of simplices.

The hull is the integer hull of the inner polytope for the family below.
More generally, nesting makes common vertices exactly the vertices of
the outer polytope that survive in the inner one.

P is the product of two standard n-simplices. The extra coordinate
'none' is slack. Q clips the corners indexed by mismatching non-slack
indices at half an edge. There are only n(n-1) additional inequalities.
A generator list for Q consists of the surviving corners and the
midpoints of any two distinct corners of P. Thus both inputs admit
explicit short lists of both types, with bounded coefficient sizes.

Even with both lists available, an explicit half-space description in
the original space needs at least 2^n rows. This rules out polynomial
total time in the input length in variable dimension. The conclusion
concerns ordinary inequalities, without auxiliary variables.
-/

namespace OMA.S_mo_332406
noncomputable section

abbrev Ix (n : ℕ) := Option (Fin n)
abbrev Side (n : ℕ) := Ix n → ℝ
abbrev Space (n : ℕ) := Side n × Side n
abbrev Pair (n : ℕ) := Ix n × Ix n
variable {n : ℕ}

def unitAt (i : Ix n) : Side n := fun j => if i = j then 1 else 0
def v (a : Pair n) : Space n := (unitAt a.1,unitAt a.2)
def good (a : Pair n) : Prop := a.1 = none ∨ a.2 = none ∨ a.1 = a.2
def P (n : ℕ) : Set (Space n) := stdSimplex ℝ (Ix n) ×ˢ stdSimplex ℝ (Ix n)
def Q (n : ℕ) : Set (Space n) :=
  {z ∈ P n | ∀ i j : Fin n, i ≠ j → z.1 (some i) + z.2 (some j) ≤ 3/2}
def kept (n : ℕ) : Set (Space n) := v '' {a : Pair n | good a}
def mid (a b : Pair n) := (1/2 : ℝ) • (v a + v b)
def gen (n : ℕ) : Set (Space n) :=
  kept n ∪ (fun t : Pair n × Pair n => mid t.1 t.2) '' {t | t.1 ≠ t.2}
def common (n : ℕ) := (Q n).extremePoints ℝ ∩ (P n).extremePoints ℝ

def Claim : Prop :=
  (∀ (n : ℕ) (A B : Set (Space n)), B ⊆ A →
    B.extremePoints ℝ ∩ A.extremePoints ℝ = B ∩ A.extremePoints ℝ) ∧
  (∀ m : ℕ, 1 ≤ m →
    P m = convexHull ℝ (Set.range v) ∧ Q m = convexHull ℝ (gen m) ∧
    Q m ⊆ P m ∧ (common m).Nonempty ∧ common m = kept m ∧
    ∀ (k : ℕ) (L : Fin k → Space m →ₗ[ℝ] ℝ) (b : Fin k → ℝ),
      convexHull ℝ (common m) = {x | ∀ j, L j x ≤ b j} → 2 ^ m ≤ k)

end

theorem main : Claim := by
  sorry

end OMA.S_mo_332406
