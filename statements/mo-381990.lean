import Mathlib

/-!
# Trees and spans of edge labels

Source: https://mathoverflow.net/questions/381990

The revised question asks whether the span of the root-to-leaf label sums has dimension
at least m/k - r when there are m leaves, each letter occurs at most k times, and r is
the largest number of disjoint paths satisfying the repeated-letter and ancestor conditions.

The answer is no even if disjoint paths are allowed to share endpoints, as in Petrov's
comment. Use a spine with edge labels x₁, -x₁, x₂, -x₂, x₃, -x₃, x₄, and attach
one leaf by an edge labelled -xᵢ at each odd spine vertex 2i-1. All four leaf sums
vanish and each letter occurs at most three times. A path with a repeated letter has
an inner spine vertex. Two such paths either have distinct inner spine vertices,
violating the ancestor condition, or use four incident edges at a vertex of degree at
most three, forcing an edge in common. The example has r = 1, so 0 < 4/3 - 1.

Vertices 0 through 7 form the spine. Vertices 8 through 11 are the attached leaves.
The nonroot vertices index edges by their child, and the theorem checks the occurrence
bound, the leaf count, the maximal family size, and the failed dimension bound. The
partial self-answer on the page leaves this inequality undecided.
-/

namespace OMA.S_mo_381990

open scoped BigOperators

abbrev Vertex := Fin 12
abbrev Letter := Fin 4

def parent (v : Vertex) : Vertex :=
  if h : v.val < 8 then ⟨v.val - 1, by omega⟩
  else ⟨2 * (v.val - 8) + 1, by omega⟩

def Adj (a b : Vertex) : Prop := (b ≠ 0 ∧ parent b = a) ∨ (a ≠ 0 ∧ parent a = b)
instance (a b : Vertex) : Decidable (Adj a b) := inferInstanceAs (Decidable (_ ∨ _))

/-- If y is nonroot, its ancestors are the spine vertices from 0 to its parent. -/
def Anc (x y : Vertex) : Prop := y ≠ 0 ∧ x.val ≤ (parent y).val

def IsLeaf (v : Vertex) : Prop := ∀ w : Vertex, w ≠ 0 → parent w ≠ v
instance (v : Vertex) : Decidable (IsLeaf v) := inferInstanceAs (Decidable (∀ w : Vertex, _))

def letter (v : Vertex) : Letter :=
  if h : v.val < 8 then ⟨(v.val - 1) / 2, by omega⟩
  else ⟨v.val - 8, by omega⟩

def weight (v : Vertex) (i : Letter) : ℚ :=
  if letter v = i then if v.val < 8 ∧ v.val % 2 = 1 then 1 else -1 else 0

def leafSum (v : Vertex) : Letter → ℚ :=
  fun i => ∑ e : Vertex, if e ≠ 0 ∧ (e = v ∨ e.val ≤ (parent v).val) then weight e i else 0

def leafSpan : Submodule ℚ (Letter → ℚ) :=
  Submodule.span ℚ {w | ∃ v : Vertex, IsLeaf v ∧ leafSum v = w}

structure Path where
  length : ℕ
  vertex : Fin (length + 1) → Vertex
  injective : Function.Injective vertex
  adjacent : ∀ i : Fin length, Adj (vertex i.castSucc) (vertex i.succ)

def edge (p : Path) (i : Fin p.length) : Vertex :=
  max (p.vertex i.castSucc) (p.vertex i.succ)

def Admissible (p : Path) : Prop :=
  ∃ i j : Fin p.length, i ≠ j ∧ letter (edge p i) = letter (edge p j)

def Above (p q : Path) : Prop :=
  ∃ (i : Fin (p.length + 1)) (j : Fin (q.length + 1)),
    0 < i.val ∧ i.val < p.length ∧ Anc (p.vertex i) (q.vertex j)

def Compatible (p q : Path) : Prop :=
  (∀ (i : Fin p.length) (j : Fin q.length), edge p i ≠ edge q j) ∧
  ¬ Above p q ∧ ¬ Above q p

def Family (F : Finset Path) : Prop :=
  (∀ p ∈ F, Admissible p) ∧ (∀ p ∈ F, ∀ q ∈ F, p ≠ q → Compatible p q)

theorem main :
    (∀ i : Letter, (Finset.univ.filter (fun e : Vertex => e ≠ 0 ∧ letter e = i)).card ≤ 3) ∧
    (Finset.univ.filter IsLeaf).card = 4 ∧
    (∀ F : Finset Path, Family F → F.card ≤ 1) ∧
    (∃ F : Finset Path, Family F ∧ F.card = 1) ∧
    (Module.finrank ℚ leafSpan : ℚ) < 4 / 3 - 1 := by
  sorry

end OMA.S_mo_381990
