import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# A linear-time sparse basis for the adjacency nullspace of a tree

Original question: https://mathoverflow.net/questions/253831
The question uses the number of vertices as the input-size parameter. A tree is
given by its edges or adjacency lists; a vector is output as a list of nonzero
vertex/sign pairs. The last comment on the original post explicitly distinguishes
this output from a dense array. All vectors are interpreted over the reals.

Here each vertex of a labeled rooted tree is a leaf of the input representation.
Grafting attaches a new child tree to the root of the current tree. An adjacency-
list traversal produces this representation in linear time, making one leaf per
vertex and one graft per edge. The coverage clause includes every finite tree
and the correctness clause applies to every encoding respecting its labels.

The algorithm is given in full as a witness. Each build transition reads two
constant-size states and uses cached support sizes and references to signed
binary trees. The metered writer visits shared subtrees again on each output
and charges every written pair. On a word RAM the labels and counters take
O(log(n+1)) bits and each counted event costs a bounded number of word
operations. The interpreter never queries dense matrix coordinates or computes
a kernel basis using an oracle. The bound of ten counts these events, not CPU
instructions. Decoding and the adjacency matrix only specify correctness.

Jaume, Molina, Pastine and Safe, Linear Algebra and its Applications 549
(2018), Theorem 15 and Corollary 16, give an output-sensitive algorithm and
compute the minimum output size. This statement establishes a linear bound
in the vertex count and gives an explicit attaining algorithm.
-/

namespace OMA.S_mo_253831

inductive Tree where
  | leaf
  | graft (p c : Tree)
  deriving Repr

def Tree.Vertex : Tree → Type
  | .leaf => Unit
  | .graft p c => Sum p.Vertex c.Vertex

instance Tree.vertexFintype : (t : Tree) → Fintype t.Vertex
  | .leaf => inferInstanceAs (Fintype Unit)
  | .graft p c => by
    letI := vertexFintype p
    letI := vertexFintype c
    exact inferInstanceAs (Fintype (Sum p.Vertex c.Vertex))

instance Tree.vertexDecidableEq : (t : Tree) → DecidableEq t.Vertex
  | .leaf => inferInstanceAs (DecidableEq Unit)
  | .graft p c => by
    letI := vertexDecidableEq p
    letI := vertexDecidableEq c
    exact inferInstanceAs (DecidableEq (Sum p.Vertex c.Vertex))

abbrev Val (t : Tree) := t.Vertex → ℚ

def Tree.rootVertex : (t : Tree) → t.Vertex
  | .leaf => ()
  | .graft p _ => Sum.inl p.rootVertex

def Tree.rel : (t : Tree) → t.Vertex → t.Vertex → Prop
  | .leaf, _, _ => False
  | .graft p _, .inl i, .inl j => p.rel i j
  | .graft _ c, .inr i, .inr j => c.rel i j
  | .graft p c, .inl i, .inr j => i = p.rootVertex ∧ j = c.rootVertex
  | .graft p c, .inr j, .inl i => i = p.rootVertex ∧ j = c.rootVertex

def Tree.graph (t : Tree) : SimpleGraph t.Vertex where
  Adj := t.rel
  symm := ⟨by
    induction t with
    | leaf => intro _ _ h; exact h
    | graft p c hp hc =>
      rintro (i | i) (j | j) h
      · exact hp _ _ h
      · exact h
      · exact h
      · exact hc _ _ h⟩
  loopless := ⟨by
    induction t with
    | leaf => exact fun _ h => h
    | graft p c hp hc =>
      rintro (i | i)
      · exact hp i
      · exact hc i⟩

end OMA.S_mo_253831

namespace OMA.S_mo_253831

inductive Mode where | V | S
  deriving DecidableEq, Repr

inductive Step where | vv | vs | svP | svC | ss
  deriving DecidableEq, Repr

namespace Step

def om : Step → Mode
  | .vs => .V
  | .vv | .svP | .svC | .ss => .S

end Step

end OMA.S_mo_253831

namespace OMA.S_mo_253831.RAM

/-- Leaf identifiers are already present in the input. Reading one costs one word. -/
inductive Input : Tree → Type where
  | leaf (label : Nat) : Input .leaf
  | graft {p c : Tree} (left : Input p) (right : Input c) : Input (.graft p c)

def Input.label {t : Tree} : Input t → t.Vertex → Nat
  | .leaf v => fun _ => v
  | .graft l r => Sum.elim l.label r.label

/-- Relabel an abstract graft tree for the input specification. The RAM program
    accepts the labeled tree itself and never evaluates a chain of coordinate injections. -/
def Input.fromLabels : (t : Tree) → (t.Vertex → Nat) → Input t
  | .leaf, f => .leaf (f ())
  | .graft p c, f =>
    .graft (fromLabels p (fun i => f (.inl i))) (fromLabels c (fun i => f (.inr i)))

/-- A full binary rope. A difference node stores two references, never copies the children. -/
inductive Rope where
  | leaf (label : Nat)
  | diff (plus minus : Rope)
  deriving Repr

abbrev Entry := Nat × Bool
abbrev Row := List Entry

/-- Interpretation for proofs. The executable output routine does not call this. -/
def coeff : Row → Nat → ℚ
  | [], _ => 0
  | (v,neg) :: tail, k => (if v = k then (if neg then -1 else 1) else 0) + coeff tail k

def decoded {t : Tree} (u : Input t) (r : Row) : Val t := fun i => coeff r (u.label i)

/-- The sign bit is true precisely for a negative coefficient. -/
def Rope.write : Rope → Bool → Row → Row
  | .leaf v, neg, tail => (v, neg) :: tail
  | .diff p c, neg, tail => p.write neg (c.write (!neg) tail)

def Rope.leaves : Rope → Nat
  | .leaf _ => 1
  | .diff l r => l.leaves + r.leaves

/-- Recursive node inspections during one execution of write, counting shared visits anew. -/
def Rope.visits : Rope → Nat
  | .leaf _ => 1
  | .diff l r => l.visits + r.visits + 1

/-- Output rows are retained by reference and combined with one builder node. -/
inductive Rows where
  | nil
  | branch (left right : Rows) (newRow : Option Rope)
  deriving Repr

def Rows.write : Rows → List Row → List Row
  | .nil, tail => tail
  | .branch l r x, tail =>
    l.write (r.write (match x with | none => tail | some v => v.write false [] :: tail))

def Rows.entries : Rows → Nat
  | .nil => 0
  | .branch l r x => l.entries + r.entries + (x.map Rope.leaves).getD 0

def Rows.cells : Rows → Nat
  | .nil => 1
  | .branch l r _ => l.cells + r.cells + 1

def Rows.ropeVisits : Rows → Nat
  | .nil => 0
  | .branch l r x => l.ropeVisits + r.ropeVisits + (x.map Rope.visits).getD 0

def entries : List Row → Nat
  | [] => 0
  | r :: rs => r.length + entries rs

structure State where
  mode : Mode
  size : Nat
  act : Rope
  closed : Rows

def step (P C : State) : Step :=
  match P.mode, C.mode with
  | .V, .V => .vv
  | .V, .S => .vs
  | .S, .V => if P.size ≤ C.size then .svP else .svC
  | .S, .S => .ss

def join (P C : State) (z : Step) : State :=
  let (x, n, newRow) : Rope × Nat × Option Rope := match z with
    | .vv => (C.act, C.size, none)
    | .vs => (.diff P.act C.act, P.size + C.size, none)
    | .svP => (P.act, P.size, some (.diff C.act P.act))
    | .svC => (C.act, C.size, some (.diff P.act C.act))
    | .ss => (P.act, P.size, none)
  ⟨z.om, n, x, .branch P.closed C.closed newRow⟩

/-- One constant-size allocation at a leaf and a constant-size transition at a graft. -/
def build {t : Tree} : Input t → State
  | .leaf v => ⟨.V, 1, .leaf v, .nil⟩
  | .graft p c =>
    let P := build p
    let C := build c
    join P C (step P C)

def vertices : Tree → Nat
  | .leaf => 1
  | .graft p c => vertices p + vertices c

/-- Finalization writes the active rope only for root-value mode. -/
def finish (P : State) : List Row :=
  P.closed.write (match P.mode with | .V => [P.act.write false []] | .S => [])

def output {t : Tree} (u : Input t) : List Row := finish (build u)

def printed (P : State) : Nat :=
  P.closed.entries + match P.mode with | .V => P.act.leaves | .S => 0

/-- Actual recursive inspections of ropes in the final printing pass. -/
def printVisits (P : State) : Nat :=
  P.closed.ropeVisits + match P.mode with | .V => P.act.visits | .S => 0

/-- One input visit (build) and one builder visit (printing) per builder cell,
    one rope inspection per visited rope node, and one output write per leaf.
    Fixed-size records, label words, sign toggles and cached integer arithmetic
    each take constant time in this persistent-reference word-RAM model. -/
def work (P : State) : Nat :=
  2 * P.closed.cells + printVisits P + printed P

end OMA.S_mo_253831.RAM

namespace OMA.S_mo_253831.RAM

/-- A metered version of the output writer. A leaf inspects a rope node and
    writes one coordinate pair. An internal node inspects one reference pair. -/
def Rope.writeMeter : Rope → Bool → Row → Row × Nat
  | .leaf v, neg, tail => ((v, neg) :: tail, 2)
  | .diff p c, neg, tail =>
    let (t, nc) := c.writeMeter (!neg) tail
    let (r, np) := p.writeMeter neg t
    (r, nc + np + 1)

def emitMeter (r : Option Rope) (tail : List Row) : List Row × Nat :=
  match r with
  | none => (tail, 0)
  | some v =>
    let (row, n) := v.writeMeter false []
    (row :: tail, n)

/-- Every pass through a builder node is charged once, even when no row is emitted. -/
def Rows.writeMeter : Rows → List Row → List Row × Nat
  | .nil, tail => (tail, 1)
  | .branch l r x, tail =>
    let (ts, nx) := emitMeter x tail
    let (rs, nr) := r.writeMeter ts
    let (ls, nl) := l.writeMeter rs
    (ls, nx + nr + nl + 1)

/-- Charge one fixed-size state transition per input node. -/
def buildMeter {t : Tree} : Input t → State × Nat
  | .leaf v => (⟨.V, 1, .leaf v, .nil⟩, 1)
  | .graft p c =>
    let (P, np) := buildMeter p
    let (C, nc) := buildMeter c
    (join P C (step P C), np + nc + 1)

/-- Returns the sparse rows and the number of charged operations in this execution. -/
def execute {t : Tree} (u : Input t) : List Row × Nat :=
  let (p, nb) := buildMeter u
  let (ts, na) := emitMeter (match p.mode with | .V => some p.act | .S => none) []
  let (rs, nr) := p.closed.writeMeter ts
  (rs, nb + na + nr)

end OMA.S_mo_253831.RAM

namespace OMA.S_mo_253831

open scoped Matrix

/-- An output row stores only labeled coordinates and their signs. The dense
    interpretation here is used to state correctness, not to run the algorithm. -/
def outputVector {n : ℕ} (rows : List RAM.Row) (i : Fin rows.length) (v : Fin n) : ℝ :=
  ((RAM.coeff (rows.get i) v.val : ℚ) : ℝ)

/-- The ordinary real adjacency kernel, interpreted on the original vertex
    labels. Linear independence and the span equality make the output a basis. -/
def IsOutputBasis {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rows : List RAM.Row) : Prop :=
  LinearIndependent ℝ (outputVector (n := n) rows) ∧
    ∀ x : Fin n → ℝ,
      x ∈ Submodule.span ℝ (Set.range (outputVector (n := n) rows)) ↔
        G.adjMatrix ℝ *ᵥ x = 0

/-- Every labeled finite tree admits the input representation. For *every*
    faithful encoding the same explicit algorithm outputs a basis of the
    given adjacency matrix, at most two entries per vertex in total and at
    most ten counted operations per vertex in the specified cost model. -/
theorem main :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTree →
      ∃ (t : Tree) (e : t.graph ≃g G) (u : RAM.Input t),
        ∀ v, u.label v = (e v).val) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (t : Tree) (e : t.graph ≃g G) (u : RAM.Input t),
      (∀ v, u.label v = (e v).val) →
        IsOutputBasis G (RAM.execute u).1 ∧
        (∀ row ∈ (RAM.execute u).1, (row.map Prod.fst).Nodup ∧
          ∀ k ∈ row.map Prod.fst, k < n) ∧
        RAM.entries (RAM.execute u).1 ≤ 2 * n ∧
        (RAM.execute u).2 ≤ 10 * n) := by
  sorry

end OMA.S_mo_253831
