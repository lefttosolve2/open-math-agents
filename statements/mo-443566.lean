import Mathlib

/-!
# Sweeping out the disk: restrictions and a sequence of billiard nets

Source: https://mathoverflow.net/questions/443566 (Leo Moos)
Credit: @asternberg

The question invites guesses for the shapes and asks in particular for
a natural sequence with the right growth. We give a restriction on all
the finite outputs and an explicit rule for candidates. It works even
with a prescribed divergent target and *vanishing absolute* length error.

A finite free-boundary net in the closed unit disk is specified by a
weighted graph, straight edges and force balance. Each edge points from
src to dst with unit direction u. The resultant can be nonzero only on
the unit circle and then has to be normal to it. Crossings can be left
unsubdivided since opposite tangents cancel in pairs. Multiplicities
are positive integers. No bound on the graph or valences is assumed.

For each incidence table and multiplicities, all lengths lie in one
finite algebraic set. So do the normalized lengths for fixed p. By
the classical transcendence of π this precludes exact equality with
π√p for positive integer p.

For candidates take one periodic billiard walk. Its vertices lie on
the boundary, all segments have the same positive length less than two,
and the sum of the adjacent chords at every vertex is normal. Repeated
traversals count with multiplicity. For target t take floor(t/(2π))+1
turns, with the least number n of equal steps of angle < π giving total
length above t. This approaches even the sharp Weyl target π√p to o(1).
The shape prediction is a model, with no claim of min-max selection.
-/

namespace OMA.S_mo_443566
open Filter Real
open scoped Topology
noncomputable section

abbrev Vec := Fin 2 → ℝ
structure Graph (n k : ℕ) where
  src : Fin k → Fin n
  dst : Fin k → Fin n
  extra : Fin k → ℕ

structure Frame (n k : ℕ) where
  p : Fin n → Vec
  u : Fin k → Vec
  len : Fin k → ℝ
  reaction : Fin n → ℝ

variable {n k : ℕ}
def weight (g : Graph n k) (e : Fin k) := g.extra e + 1
def dot (x y : Vec) := ∑ j, x j * y j

def net (g : Graph n k) (a : Frame n k) : Prop :=
  (∀ i, dot (a.p i) (a.p i) ≤ 1 ∧
    a.reaction i * (dot (a.p i) (a.p i) - 1) = 0) ∧
  (∀ e, 0 < a.len e ∧ dot (a.u e) (a.u e) = 1 ∧
    ∀ j, a.p (g.dst e) j = a.p (g.src e) j + a.len e * a.u e j) ∧
  ∀ i j, ∑ e, (weight g e : ℝ) *
    ((if g.dst e = i then a.u e j else 0) -
     (if g.src e = i then a.u e j else 0)) = a.reaction i * a.p i j

def total (g : Graph n k) (a : Frame n k) := ∑ e, (weight g e : ℝ) * a.len e
def spectrum (g : Graph n k) := {L : ℝ | ∃ a, net g a ∧ total g a = L}

def billiard (N : ℕ) (s : ℝ) : Prop :=
  0 < N ∧ 0 < s ∧ s < 2 ∧
  ∃ x y : ℕ → ℝ, ∀ j,
    x j ^ 2 + y j ^ 2 = 1 ∧
    x (j + N) = x j ∧ y (j + N) = y j ∧
    (x (j+1) - x j)^2 + (y (j+1) - y j)^2 = s^2 ∧
    ∃ c : ℝ, x j + x (j+2) = c*x (j+1) ∧ y j + y (j+2) = c*y (j+1)

def turns (t : ℝ) := ⌊t / (2*π)⌋₊ + 1
def step (h N : ℕ) := 2 * sin (π * h / N)
def star (h N : ℕ) := (N:ℝ) * step h N
def exceeds (t : ℝ) (N : ℕ) := 2 * turns t < N ∧ t < star (turns t) N

theorem main :
    (∀ n k (g : Graph n k), (spectrum g).Finite ∧
      ∀ L ∈ spectrum g, IsAlgebraic ℚ L ∧ ∀ p : ℕ, IsAlgebraic ℚ (L / √p)) ∧
    ∃ N : ℝ → ℕ,
      (∀ t, IsLeast {m | exceeds t m} (N t) ∧ billiard (N t) (step (turns t) (N t))) ∧
      Tendsto (fun t => star (turns t) (N t) - t) atTop (𝓝 0) ∧
      Tendsto (fun p : ℕ => let t := π * √p; star (turns t) (N t) - t) atTop (𝓝 0) := by
  sorry

end
end OMA.S_mo_443566
