import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Listing transitive real equiangular lines

Source: https://mathoverflow.net/questions/349647
Credit: @siddsg7. Background on Seidel switching: https://doi.org/10.1016/j.jcta.2015.09.008
Related desk notes by @thematthewdunlop-cpu and @sturdy4days on
switching classes and enumeration bounds. The odd-order normalization
is the Euler graph convention in switching theory.

Fix the number of lines, dimension and absolute inner product a.
Orthogonal lines form one transitive type whenever realizable.
For 0 < a < 1, record the signs of the unit Gram entries, using +1
on the diagonal. Negative entries are graph edges. Reversing a vector
switches its signs. Rooting at r makes that row positive, leaving an
ordinary graph on the remaining vertices.

Enumerate these graphs up to ordinary isomorphism. Test realizability
by the displayed Gram equations (or positive semidefiniteness and the
rank bound). For every change of root, require rooted isomorphism.
This is exact: among transitive systems each unrooted line type occurs
only once for a fixed root. A cheap preliminary rejection test compares
the sums of the entries of the rerooted matrices.

For odd n the row products give an alternative: enumerate ordinary
vertex-transitive graphs, retaining their canonical forms and testing
Gram feasibility. No switching search is required. For even n the row
product partition must be trivial or balanced. All tests concern real
lines. If the angle is unspecified, keep a as a parameter in the Gram
equations, since the types can form continuous families.
-/

namespace OMA.S_mo_349647
noncomputable section
open scoped RealInnerProductSpace

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Frame (n d : ℕ) := Fin n → Vec d
abbrev Code (n : ℕ) := Fin n → Fin n → ℝ
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
variable {n d : ℕ}

def signs (A : Code n) : Prop :=
  (∀ i j, A i j * A i j = 1) ∧ (∀ i, A i i = 1) ∧ ∀ i j, A i j = A j i

def realizes (a : ℝ) (A : Code n) (V : Frame n d) : Prop :=
  signs A ∧ ∀ i j, ⟪V i,V j⟫ = A i j * (if i = j then 1 else a)

def motion (V W : Frame n d) (σ : Perm n) : Prop :=
  ∃ (T : Vec d ≃ₗᵢ[ℝ] Vec d) (s : Fin n → ℝ),
    (∀ i, s i * s i = 1) ∧ ∀ i, T (V i) = s i • W (σ i)

def transitive (V : Frame n d) : Prop :=
  ∀ i j, ∃ σ : Perm n, σ i = j ∧ motion V V σ

def switched (A : Code n) (s : Fin n → ℝ) : Code n := fun i j => s i * s j * A i j
def rooted (A : Code n) (r : Fin n) := switched A (A r)
def products (A : Code n) (i : Fin n) := ∏ j, A i j
def canonical (A : Code n) := switched A (products A)
def iso (A B : Code n) (σ : Perm n) := ∀ i j, B (σ i) (σ j) = A i j
def sameRoot (A B : Code n) (r t : Fin n) :=
  ∃ σ : Perm n, σ r = t ∧ iso (rooted A r) (rooted B t) σ

def Claim : Prop := ∀ {n d : ℕ} {a : ℝ} {A B : Code n} {V W : Frame n d},
  0 ≤ a → a < 1 → realizes a A V → realizes a B W →
  (a = 0 → ∀ σ : Perm n, motion V W σ) ∧
  (0 < a →
    (∀ r, realizes a (rooted A r) (fun i => A r i • V i) ∧ ∀ j, rooted A r r j = 1) ∧
    (∀ r, transitive V ↔ ∀ t, sameRoot A A r t) ∧
    (transitive W → ∀ r t, (∃ σ, motion V W σ) ↔ sameRoot A B r t) ∧
    (transitive V → ∀ r t,
      (∑ i, ∑ j, rooted A r i j) = ∑ i, ∑ j, rooted A t i j) ∧
    (Odd n → ∀ σ, motion V W σ ↔ iso (canonical A) (canonical B) σ) ∧
    (Even n → transitive V →
      (∀ i j, products A i = products A j) ∨ ∑ i, products A i = 0))

end

theorem main : Claim := by
  sorry

end OMA.S_mo_349647
