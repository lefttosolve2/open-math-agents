import Mathlib

/-!
# The UC-condition for a Dyck path

Source: https://mathoverflow.net/questions/372054
Dyck path convention: https://arxiv.org/abs/1811.05846, Proposition 2.8.

This states the independent question asking which Dyck paths satisfy the
two-sided UC-condition. Vertices are numbered from 0 to n. At vertical
line i the top of the Dyck region is r(i) = i + c(i) - 1, where c is
the inclusive area sequence. At horizontal line j its left edge is l(j).
A nontrivial step from i to i+1 exists for each i<n in this conventional
bijection with linearly oriented Nakayama algebras.

We use the interval model of the associated Nakayama algebra: the
indecomposable projective at i is [i,r(i)] and the simple at i is [i,i].
A module [a,b] has one copy of the ground field at each of its vertices
and identity arrows inside its support. Its injective envelope is
[l(b),b]. In the linearly oriented quiver, the injective at b is the
dual of the left projective at b, supported on the paths into b.
The nonzero submodules of [l(b),b] are terminal intervals, so the
inclusion of [a,b] is essential. Its quotient is [l(b),a-1],
or zero if l(b)=a. The recursive list below thus records the dimensions
of the terms of the minimal injective coresolution, over any field.
-/

namespace OMA.S_mo_372054

structure DyckRegion (n : ℕ) where
  r : ℕ → ℕ
  l : ℕ → ℕ
  right_bounds : ∀ i, i ≤ n → i ≤ r i ∧ r i ≤ n
  left_bounds : ∀ j, j ≤ n → l j ≤ j
  right_mono : ∀ i j, i ≤ j → j ≤ n → r i ≤ r j
  left_mono : ∀ i j, i ≤ j → j ≤ n → l i ≤ l j
  incidence : ∀ i j, i ≤ n → j ≤ n → (l j ≤ i ↔ j ≤ r i)
  edge : ∀ i, i < n → i < r i

def DyckRegion.dual {n : ℕ} (D : DyckRegion n) : DyckRegion n where
  r i := n - D.l (n - i)
  l j := n - D.r (n - j)
  right_bounds := by
    intro i hi
    have h := D.left_bounds (n - i) (by omega)
    omega
  left_bounds := by
    intro j hj
    have h := (D.right_bounds (n - j) (by omega)).1
    omega
  right_mono := by
    intro i j hij hj
    have h := D.left_mono (n - j) (n - i) (by omega) (by omega)
    omega
  left_mono := by
    intro i j hij hj
    have h := D.right_mono (n - j) (n - i) (by omega) (by omega)
    omega
  incidence := by
    intro i j hi hj
    have h := D.incidence (n - j) (n - i) (by omega) (by omega)
    change n - D.r (n - j) ≤ i ↔ j ≤ n - D.l (n - i)
    constructor
    · intro hleft
      have hr : n - i ≤ D.r (n - j) := by omega
      have hl := h.mpr hr
      omega
    · intro hright
      have hbound := D.left_bounds (n - i) (by omega)
      have hl : D.l (n - i) ≤ n - j := by omega
      have hr := h.mp hl
      omega
  edge := by
    intro i hi
    have he := D.edge (n - i - 1) (by omega)
    have h := (D.incidence (n - i - 1) (n - i) (by omega) (by omega)).2 (by omega)
    omega

/-- In this definition the indices of the supported vertices form [a,b). -/
def injectiveLengths (l : ℕ → ℕ) (a b : ℕ) : List ℕ :=
  if h : a < b then
    (b - l (b - 1)) :: injectiveLengths l (l (b - 1)) a
  else []
termination_by b

def alternating : List ℕ → ℤ
  | [] => 0
  | d :: ds => (d : ℤ) - alternating ds

def RightUC {n : ℕ} (D : DyckRegion n) : Prop :=
  ∃ i ≤ n,
    (injectiveLengths D.l i (i + 1)).length = 2 ∧
    ∃ d ds, injectiveLengths D.l i (D.r i + 1) = d :: ds ∧
      (d : ℤ) ≤ 2 * alternating ds

def UC {n : ℕ} (D : DyckRegion n) : Prop := RightUC D ∧ RightUC D.dual

/-- An endpoint condition involving only the Dyck region. -/
def endpointCriterion {n : ℕ} (D : DyckRegion n) : Prop :=
  ∃ i ≤ n, 0 < i ∧ D.l i < i ∧ D.l (i - 1) = D.l i ∧
    2 * (D.r i + 1 - i) ≤ D.r i + 1 - D.l (D.r i)

theorem main : ∀ {n : ℕ} (D : DyckRegion n),
    UC D ↔ endpointCriterion D ∧ endpointCriterion D.dual := by
  sorry

end OMA.S_mo_372054
