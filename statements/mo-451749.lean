import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Graph-theoretic quasi-crystals?

Source: https://mathoverflow.net/questions/451749

Álvarez López and Barral Lijó study this notion as minimality in the canonical
partition of the space of pointed graphs (Sections 2.1 and 2.6 of
https://arxiv.org/abs/2002.08662v1). The classes of their partition are the
re-rooting orbits. They characterize minimality by density of every partition
class in the set.

The ambient space consists of rooted isomorphism classes of connected, locally
finite simple graphs. `LocalClosure` tests closure against the neighborhoods
specified in the question, using rooted isomorphisms of induced balls.
`MinimalClosedRerooting` is the author's condition on arbitrary subsets of this
space. The equivalent condition expresses the published characterization by
requiring that every rooted ball occurring in the subset occurs somewhere in
every graph represented in it. Applied to an orbit closure, this also identifies
the author's pseudotransitivity. The vertex degrees may be unbounded.
-/

namespace OMA.S_mo_451749

universe u

/-- A connected, locally finite simple graph with a distinguished vertex. -/
structure RootedGraph where
  V : Type u
  graph : SimpleGraph V
  root : V
  connected : graph.Connected
  locallyFinite : ∀ v : V, (graph.neighborSet v).Finite

/-- The underlying graph with a possibly different distinguished vertex. -/
def RootedGraph.reroot (G : RootedGraph) (v : G.V) : RootedGraph :=
  { G with root := v }

instance : Setoid RootedGraph.{u} where
  r G H := ∃ f : G.graph ≃g H.graph, f G.root = H.root
  iseqv := ⟨
    fun G => ⟨SimpleGraph.Iso.refl, rfl⟩,
    fun ⟨f, hf⟩ => ⟨f.symm, by rw [← hf]; exact f.symm_apply_apply _⟩,
    fun ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f.trans g, by change g (f _) = _; rw [hf, hg]⟩⟩

/-- The points of the local space are rooted graph isomorphism classes. -/
abbrev RootedClass := Quotient (inferInstance : Setoid RootedGraph.{u})

def rootedClass (G : RootedGraph.{u}) : RootedClass.{u} := Quotient.mk _ G

/-- The closed graph-distance ball, regarded as a vertex set. -/
def RootedGraph.ball (G : RootedGraph) (r : ℕ) : Set G.V :=
  {v | G.graph.edist G.root v ≤ (r : ℕ∞)}

def RootedGraph.ballRoot (G : RootedGraph) (r : ℕ) : G.ball r :=
  ⟨G.root, by simp [RootedGraph.ball]⟩

/-- Two radius-`r` induced subgraphs are isomorphic by a root-preserving map. -/
def SameBall (r : ℕ) (G H : RootedGraph.{u}) : Prop :=
  ∃ f : G.graph.induce (G.ball r) ≃g H.graph.induce (H.ball r),
    f (G.ballRoot r) = H.ballRoot r

/-- The subset obtained by changing the distinguished vertex. -/
def rerootingOrbit (G : RootedGraph.{u}) : Set RootedClass.{u} :=
  Set.range fun v : G.V => rootedClass (G.reroot v)

/-- Closure in the rooted-ball neighborhood basis. -/
def LocalClosure (A : Set RootedClass.{u}) : Set RootedClass.{u} :=
  {x | ∃ G : RootedGraph.{u}, rootedClass G = x ∧
    ∀ r : ℕ, ∃ H : RootedGraph.{u}, rootedClass H ∈ A ∧ SameBall r G H}

def LocalClosed (A : Set RootedClass.{u}) : Prop := LocalClosure A ⊆ A

def RerootInvariant (A : Set RootedClass.{u}) : Prop :=
  ∀ G : RootedGraph.{u}, rootedClass G ∈ A → rerootingOrbit G ⊆ A

def MinimalClosedRerooting (A : Set RootedClass.{u}) : Prop :=
  A.Nonempty ∧ LocalClosed A ∧ RerootInvariant A ∧
    ∀ B ⊆ A, B.Nonempty → LocalClosed B → RerootInvariant B → B = A

/-- The author's minimal sets are exactly the minimal sets of the canonical
partition of the space of pointed graphs, expressed by density of each class. -/
theorem main : ∀ A : Set RootedClass.{u},
    MinimalClosedRerooting A ↔
      A.Nonempty ∧ LocalClosed A ∧ RerootInvariant A ∧
        ∀ G H : RootedGraph.{u}, rootedClass G ∈ A → rootedClass H ∈ A →
          ∀ r : ℕ, ∃ v : G.V, SameBall r H (G.reroot v) := by sorry

end OMA.S_mo_451749
