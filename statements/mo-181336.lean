import Mathlib

/-!
# Expanding graphs from iterated zig-zag product

Source: https://mathoverflow.net/questions/181336
Credit: @bufoproover

The source recalls the Reingold–Vadhan–Wigderson bound
λ(H zz G) ≤ λ(H) + λ(G) and the expander construction that squares the
outer graph before each zig-zag step. Can one omit the squaring and choose
a fixed graph Γ such that Γₙ₊₁ = Γₙ zz Γ is an expanding family?
`IteratedExpansion` states the affirmative answer to this question.

The source also asks whether a zig-zag step necessarily increases the
second eigenvalue of the outer graph. The spectral clauses of `main`
answer this separately: the second eigenvalue cannot decrease, but it
need not strictly increase. For example, a gadget with one vertex and
one loop port leaves the outer graph unchanged up to relabeling.
Nondecrease alone does not decide the iteration question.

Graphs are finite undirected regular multigraphs. An involutive port map
sends each vertex and outgoing port to the destination vertex and return
port. Each port contributes one adjacency entry, including for a loop;
parallel edges count with multiplicity. The outer ports are indexed by
the gadget vertices. A zig-zag step follows a gadget edge, an outer edge,
and another gadget edge. The outgoing product port is the ordered pair
of gadget ports used, and the return port consists of the corresponding
return ports in reverse order. For a single step the outer graph has at
least two vertices, both degrees are positive, and the outer degree
equals the number of gadget vertices.

The iteration starts at zero with a compatible seed Γ₀ chosen along
with Γ, since the source does not prescribe a seed. The seed has at least
two vertices. For a gadget of positive degree d, the gadget vertices
and outer ports are indexed by ordered pairs of gadget ports, so the
outer degree is d² at every step. The product port pairs are used as the
outer port labels at the next step.

An expanding family has vertex counts tending to infinity and a uniform
gap ε > 0 such that λ(Γₙ) ≤ 1 − ε for all n ≥ 0. The second largest
eigenvalue λ of the normalized adjacency matrix is ordered by value
with multiplicity, not by absolute value. It is expressed as the
supremum of the Rayleigh quotient on unit vectors whose coordinates sum
to zero.
-/

namespace OMA.S_mo_181336

abbrev PortMap (V P : Type) := V × P → V × P

def zigZag {V W P : Type} (outer : PortMap V W) (inner : PortMap W P) :
    PortMap (V × W) (P × P) :=
  fun x =>
    let a := inner (x.1.2, x.2.1)
    let b := outer (x.1.1, a.1)
    let c := inner (b.2, x.2.2)
    ((b.1, c.1), (c.2, a.2))

def iterVertex (V W : Type) (n : ℕ) : Type :=
  Nat.rec V (fun _ T => T × W) n

def iterFintype (V W : Type) [Fintype V] [Fintype W] (n : ℕ) :
    Fintype (iterVertex V W n) :=
  Nat.rec (motive := fun k => Fintype (iterVertex V W k))
    (inferInstanceAs (Fintype V))
    (fun k ih =>
      letI : Fintype (iterVertex V W k) := ih
      inferInstanceAs (Fintype (iterVertex V W k × W))) n

def iterate {V P : Type} (seed : PortMap V (P × P))
    (inner : PortMap (P × P) P) (n : ℕ) :
    PortMap (iterVertex V (P × P) n) (P × P) :=
  Nat.rec (motive := fun k => PortMap (iterVertex V (P × P) k) (P × P))
    seed (fun _ outer => zigZag outer inner) n

noncomputable def normalizedAdjacency {V P : Type} [Fintype P]
    (r : PortMap V P) : Matrix V V ℝ :=
  letI : DecidableEq V := Classical.decEq V
  Matrix.of fun v w =>
    Finset.univ.sum (fun p : P => if (r (v, p)).1 = w then (1 : ℝ) else 0) /
      (Fintype.card P : ℝ)

noncomputable def secondEigenvalue {V P : Type} [Fintype V] [Fintype P]
    (r : PortMap V P) : ℝ :=
  sSup {a : ℝ | ∃ x : V → ℝ,
    Finset.univ.sum x = 0 ∧ dotProduct x x = 1 ∧
      a = dotProduct x (Matrix.mulVec (normalizedAdjacency r) x)}

def IteratedExpansion : Prop :=
  ∃ (m d : ℕ) (inner : PortMap (Fin d × Fin d) (Fin d))
    (seed : PortMap (Fin m) (Fin d × Fin d)) (ε : ℝ),
    2 ≤ m ∧ 0 < d ∧ Function.Involutive inner ∧
    Function.Involutive seed ∧ 0 < ε ∧
    Filter.Tendsto
      (fun n : ℕ =>
        @Fintype.card (iterVertex (Fin m) (Fin d × Fin d) n)
          (iterFintype (Fin m) (Fin d × Fin d) n))
      Filter.atTop Filter.atTop ∧
    (∀ n : ℕ,
      letI := iterFintype (Fin m) (Fin d × Fin d) n
      secondEigenvalue (iterate seed inner n) ≤ 1 - ε)

def SingleStepComparison (rel : ℝ → ℝ → Prop) : Prop :=
  ∀ (m q d : ℕ) (outer : PortMap (Fin m) (Fin q))
    (inner : PortMap (Fin q) (Fin d)),
    2 ≤ m → 0 < q → 0 < d →
    Function.Involutive outer → Function.Involutive inner →
    rel (secondEigenvalue outer) (secondEigenvalue (zigZag outer inner))

theorem main :
    IteratedExpansion ∧ SingleStepComparison (· ≤ ·) ∧
      ¬ SingleStepComparison (· < ·) := by
  sorry

end OMA.S_mo_181336
