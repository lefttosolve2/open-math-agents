import Mathlib

/-!
# Can five layers prepare the Golay logical zero with at most 44 CNOTs?

Formal statement of the open question: is there a circuit on 23 qubits that prepares
the logical zero state of the [[23,1,7]] quantum Golay code from |0>^23 using at most
44 CNOT gates arranged in at most five two-qubit layers, with arbitrary single-qubit
Clifford gates (H and S, up to phase) applied before, between and after the layers?

The cyclic binary Golay code is spanned by the 12 cyclic shifts of
g(x) = 1 + x^2 + x^4 + x^5 + x^6 + x^10 + x^11, and the target is
|0_G> = 2^(-11/2) * sum over c in C^perp of |c>.
-/

namespace OMA.Physics.golay_logical_zero_five_cnot_layers

open scoped BigOperators

/-- Bit strings on 23 wires. -/
abbrev W := Fin 23 → ZMod 2

/-- Complex state vectors of 23 qubits. -/
abbrev State := W → ℂ

/-- Support of the generator polynomial g(x) = 1 + x^2 + x^4 + x^5 + x^6 + x^10 + x^11. -/
def gSupp : Finset ℕ := {0, 2, 4, 5, 6, 10, 11}

/-- The vector of coefficients of x^j g(x), for j : Fin 12. -/
def shiftG (j : Fin 12) : W :=
  fun k => if ((k : ℕ) + 23 - (j : ℕ)) % 23 ∈ gSupp then 1 else 0

/-- The cyclic binary Golay code: the span of the 12 shifts of g. -/
def golayCode : Submodule (ZMod 2) W :=
  Submodule.span (ZMod 2) (Set.range shiftG)

/-- The binary dot product. -/
def dot (a b : W) : ZMod 2 :=
  ∑ k, a k * b k

/-- The logical zero state |0_G> = 2^(-11/2) * sum over c in C^perp of |c>. -/
noncomputable def targetState : State :=
  fun x => by
    classical
    exact if ∀ d ∈ golayCode, dot x d = 0 then (1 / (Real.sqrt 2 : ℂ)) ^ 11 else 0

/-- The all-zero computational basis state |0>^23. -/
def startState : State :=
  fun x => if x = 0 then 1 else 0

/-! ### CNOT layers -/

/-- The classical map underlying a CNOT with control i and target j. -/
def cnotFun (i j : Fin 23) (x : W) : W :=
  fun k => if k = j then x k + x i else x k

/-- A layer is legal when every CNOT joins two distinct wires and the pairs are
pairwise disjoint (a matching). -/
def LayerOk (L : Finset (Fin 23 × Fin 23)) : Prop :=
  (∀ p ∈ L, p.1 ≠ p.2) ∧
    ∀ p ∈ L, ∀ q ∈ L, p ≠ q →
      p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- Action on basis strings of the CNOTs of a layer. For a matching each wire is
touched at most once and the map is an involution, so pulling a state back along it
is the same as applying the layer forward. -/
def layerFun (L : Finset (Fin 23 × Fin 23)) (x : W) : W :=
  fun k => x k + ∑ p ∈ L, if p.2 = k then x p.1 else 0

/-- Action of a CNOT layer on states. -/
noncomputable def layerOp (L : Finset (Fin 23 × Fin 23)) (v : State) : State :=
  fun x => v (layerFun L x)

/-! ### Single-qubit Clifford gates -/

/-- A single-qubit gate: a wire together with a flag, true for S and false for H. -/
abbrev SingleGate := Fin 23 × Bool

/-- The sign (-1)^b for a bit b. -/
def bitSign (b : ZMod 2) : ℂ :=
  if b = 0 then 1 else -1

/-- The Hadamard gate on one wire. -/
noncomputable def Hfun (i : Fin 23) (v : State) : State :=
  fun x =>
    (1 / (Real.sqrt 2 : ℂ)) *
      (bitSign (x i) * v x + v (Function.update x i (x i + 1)))

/-- The phase gate S = diag(1, i) on one wire. -/
noncomputable def Sfun (i : Fin 23) (v : State) : State :=
  fun x => (if x i = 0 then 1 else Complex.I) * v x

/-- Action of a single-qubit gate on states. -/
noncomputable def singleOp (g : SingleGate) (v : State) : State :=
  match g with
  | (i, true) => Sfun i v
  | (i, false) => Hfun i v

/-! ### Circuits -/

/-- A circuit stage is either a single-qubit gate or a CNOT layer. -/
abbrev Stage := SingleGate ⊕ Finset (Fin 23 × Fin 23)

/-- A circuit is a finite sequence of stages; single-qubit gates may appear anywhere. -/
abbrev Circuit := List Stage

/-- Apply one stage. -/
noncomputable def evalStage (v : State) (s : Stage) : State :=
  match s with
  | Sum.inl g => singleOp g v
  | Sum.inr L => layerOp L v

/-- Evaluate a circuit on a state. -/
noncomputable def eval (c : Circuit) (v : State) : State :=
  c.foldl (fun v s => evalStage v s) v

/-- Every CNOT layer of the circuit is a matching on distinct wires. -/
def WellFormed (c : Circuit) : Prop :=
  ∀ L, Sum.inr L ∈ c → LayerOk L

/-- Total number of CNOT gates in a circuit. -/
def cnotCount (c : Circuit) : ℕ :=
  (c.filterMap fun s =>
    match s with
    | Sum.inr L => some L.card
    | Sum.inl _ => none).sum

/-- Number of two-qubit layers in a circuit. -/
def layerCount (c : Circuit) : ℕ :=
  (c.filterMap fun s =>
    match s with
    | Sum.inr _ => some 1
    | Sum.inl _ => none).sum

/-- The question: is there a well-formed circuit on 23 qubits with at most 44 CNOTs
in at most five layers that maps |0>^23 to |0_G> exactly, up to a unit-modulus
global phase? -/
def main : Prop :=
  ∃ c : Circuit,
    WellFormed c ∧ cnotCount c ≤ 44 ∧ layerCount c ≤ 5 ∧
      ∃ φ : ℂ, Complex.normSq φ = 1 ∧ eval c startState = φ • targetState

end OMA.Physics.golay_logical_zero_five_cnot_layers
