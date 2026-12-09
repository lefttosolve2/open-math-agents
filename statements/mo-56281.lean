import Mathlib

/-!
# Domination in Nice Lattices

Source: https://mathoverflow.net/questions/56281 (asked by Dave Pritchard)

An integer vector in `ℤ^n` is called *nice* if it has exactly two nonzero components, which sum
to zero. A lattice in `ℤ^n` is *nice* if it is the `ℤ`-span of finitely many nice vectors.

The decision problem asks, given a nice lattice `L ⊆ ℤ^n` (specified by a finite list of nice
generators in binary) and a target vector `x ∈ ℤ^n` (in binary), whether there exists `y ∈ L`
such that `y i ≥ x i` for all `i : Fin n`.

MO 56281 asks whether this decision problem lies in `P`, noting that in general lattices the
problem is NP-complete via unbounded knapsack. We show that even for nice lattices the problem
is NP-complete: it lies in `NP`, both binary Unbounded Subset Sum and 3-SAT admit deterministic
polynomial-time many-one reductions (`Turing.TM2ComputableInPolyTime` with finite stack alphabets)
to Nice Lattice Domination, and consequently Nice Lattice Domination lies in `P` only if 3-SAT
lies in `P`.
-/

namespace OMA.S_mo_56281

/-- A vector in `ℤ^n` is nice when it has exactly two nonzero components, which sum to zero. -/
def IsNiceVector {n : ℕ} (v : Fin n → ℤ) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ v i ≠ 0 ∧ v j = -v i ∧ ∀ k, k ≠ i → k ≠ j → v k = 0

/-- The nice vector `w • (e_i - e_j)` in `ℤ^n`. -/
def niceVec {n : ℕ} (i j : Fin n) (w : ℤ) : Fin n → ℤ :=
  fun k => if k = i then w else if k = j then -w else 0

/-- The lattice generated over `ℤ` by a finite family of vectors in `ℤ^n`. -/
def latticeSpan {n m : ℕ} (gens : Fin m → Fin n → ℤ) : Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ (Set.range gens)

/-- Self-delimiting 2-bit-per-symbol binary encoding of a natural number (LSB-first). -/
def encNat (n : ℕ) : List Bool :=
  (n.bits.flatMap fun b => [false, b]) ++ [true, false]

/-- Self-delimiting 2-bit-per-symbol sign-magnitude binary encoding of an integer (LSB-first). -/
def encInt (z : ℤ) : List Bool :=
  [false, decide (z < 0)] ++ (z.natAbs.bits.flatMap fun b => [false, b]) ++ [true, false]

/-- Self-delimiting unary encoding of a natural number (used only for variable counts in 3-SAT). -/
def encUnary (n : ℕ) : List Bool :=
  (List.replicate n true).flatMap (fun b => [false, b]) ++ [true, false]

/-- An instance of Domination in Nice Lattices: dimension `n`, a finite list of nice generators
`(i, j, w)` with `i ≠ j` and `w ≠ 0` representing `niceVec i j w`, and a target `x : Fin n → ℤ`. -/
structure NiceLatticeInstance where
  n : ℕ
  gens : List (Fin n × Fin n × ℤ)
  gens_valid : ∀ g ∈ gens, g.1 ≠ g.2.1 ∧ g.2.2 ≠ 0
  target : Fin n → ℤ

/-- The family of nice vectors corresponding to the generators of `I`. -/
def NiceLatticeInstance.genVecs (I : NiceLatticeInstance) : Fin I.gens.length → Fin I.n → ℤ :=
  fun k =>
    let g := I.gens.get k
    niceVec g.1 g.2.1 g.2.2

/-- Does the nice lattice of `I` contain a vector `y` dominating `I.target` componentwise? -/
def NiceLatticeInstance.IsDominated (I : NiceLatticeInstance) : Prop :=
  ∃ y ∈ latticeSpan I.genVecs, ∀ i : Fin I.n, I.target i ≤ y i

/-- Binary encoding of a nice lattice domination instance. -/
def encodeNiceLattice (I : NiceLatticeInstance) : List Bool :=
  encNat I.n ++ [true, true] ++
  (I.gens.flatMap fun g => encNat g.1.val ++ encNat g.2.1.val ++ encInt g.2.2) ++
  [true, true] ++
  ((List.finRange I.n).flatMap fun i => encInt (I.target i)) ++
  [true, true]

/-- The binary decision language of Domination in Nice Lattices. -/
def NiceLatticeDomination (w : List Bool) : Prop :=
  ∃ I : NiceLatticeInstance, encodeNiceLattice I = w ∧ I.IsDominated

/-- An instance of binary Unbounded Subset Sum: positive integer weights and a target sum. -/
structure UnboundedSubsetSumInstance where
  weights : List ℕ
  weights_pos : ∀ a ∈ weights, 0 < a
  target : ℕ

/-- Does `I.target` lie in the `ℕ`-conic combination of `I.weights`? -/
def UnboundedSubsetSumInstance.HasSolution (I : UnboundedSubsetSumInstance) : Prop :=
  ∃ c : Fin I.weights.length → ℕ,
    (∑ k : Fin I.weights.length, c k * I.weights.get k) = I.target

/-- Binary encoding of an Unbounded Subset Sum instance. -/
def encodeUSS (I : UnboundedSubsetSumInstance) : List Bool :=
  encNat I.target ++ [true, true] ++ (I.weights.flatMap encNat) ++ [true, true]

/-- The binary decision language of Unbounded Subset Sum. -/
def UnboundedSubsetSum (w : List Bool) : Prop :=
  ∃ I : UnboundedSubsetSumInstance, encodeUSS I = w ∧ I.HasSolution

/-- An instance of 3-SAT over `numVars` Boolean variables. -/
structure ThreeSATInstance where
  numVars : ℕ
  clauses : List ((Fin numVars × Bool) × (Fin numVars × Bool) × (Fin numVars × Bool))

/-- Evaluation of a literal `(var, isPositive)` under a Boolean assignment `a`. -/
def evalLit {n : ℕ} (a : Fin n → Bool) (l : Fin n × Bool) : Bool :=
  if l.2 then a l.1 else !(a l.1)

/-- Satisfiability of a 3-SAT instance. -/
def ThreeSATInstance.IsSatisfiable (Φ : ThreeSATInstance) : Prop :=
  ∃ a : Fin Φ.numVars → Bool,
    ∀ cl ∈ Φ.clauses,
      evalLit a cl.1 = true ∨ evalLit a cl.2.1 = true ∨ evalLit a cl.2.2 = true

/-- Binary encoding of a literal `(var, isPositive)`. -/
def encodeLit {n : ℕ} (l : Fin n × Bool) : List Bool :=
  [false, l.2] ++ encNat l.1.val

/-- Standard encoding of a 3-SAT instance (unary variable count, binary variable indices). -/
def encodeThreeSAT (Φ : ThreeSATInstance) : List Bool :=
  encUnary Φ.numVars ++ [true, true] ++
  (Φ.clauses.flatMap fun cl => encodeLit cl.1 ++ encodeLit cl.2.1 ++ encodeLit cl.2.2) ++
  [true, true]

/-- The binary decision language of 3-SAT. -/
def ThreeSAT (w : List Bool) : Prop :=
  ∃ Φ : ThreeSATInstance, encodeThreeSAT Φ = w ∧ Φ.IsSatisfiable

/-- Prefix-free pairing of two bitstrings: each bit of the first string is prefixed with `true`,
followed by a single `false` separator and the second string verbatim. -/
def encodePair (p : List Bool × List Bool) : List Bool :=
  p.1.flatMap (fun bit => [true, bit]) ++ (false :: p.2)

/-- Polynomial-time computation by a finite-alphabet deterministic multistack Turing machine. -/
def PolyTime {α β : Type} (input : α → List Bool) (output : β → List Bool) (f : α → β) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime input output f,
    ∀ k : machine.tm.K, Finite (machine.tm.Γ k)

/-- Deterministic polynomial-time decidability (`P`). -/
def InP (L : List Bool → Prop) : Prop :=
  ∃ decideL : List Bool → Bool,
    PolyTime id (fun b => [b]) decideL ∧ ∀ x, decideL x = true ↔ L x

/-- Nondeterministic polynomial-time verifiability (`NP`). -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ (bound : Polynomial ℕ) (verify : List Bool × List Bool → Bool),
    PolyTime encodePair (fun b => [b]) verify ∧
    ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ bound.eval x.length ∧ verify (x, w) = true

/-- Polynomial-time many-one (Karp) reducibility between binary languages. -/
def PolyTimeReducible (A B : List Bool → Prop) : Prop :=
  ∃ reduce : List Bool → List Bool,
    PolyTime id id reduce ∧ ∀ x, A x ↔ B (reduce x)

/-- Domination in Nice Lattices is in `NP`, both binary Unbounded Subset Sum and 3-SAT reduce to
it in deterministic polynomial time, and consequently it lies in `P` only if 3-SAT lies in `P`. -/
theorem main :
    InNP NiceLatticeDomination ∧
    PolyTimeReducible UnboundedSubsetSum NiceLatticeDomination ∧
    PolyTimeReducible ThreeSAT NiceLatticeDomination ∧
    (InP NiceLatticeDomination → InP ThreeSAT) := by
  sorry

end OMA.S_mo_56281
