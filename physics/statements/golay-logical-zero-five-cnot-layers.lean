import Mathlib

/-!
Formal statement of the physics problem golay-logical-zero-five-cnot-layers: Can a circuit on exactly 23 qubits prepare the logical zero of the [[23,1,7]] quantum Golay code with at most 44 CNOTs in at most five two-qubit layers?
https://lefttosolve.com/physics/p/golay-logical-zero-five-cnot-layers
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @itsreiji.

Modelling choices:
* The 23-qubit state space is `Fin 23 → Fin 2 → ℂ` (one complex amplitude per basis vector).
* The binary Golay code `C ⊆ F_2^23` is the span of the coefficient vectors of `x^j g(x)`,
  `0 ≤ j ≤ 11`, `g(x) = 1 + x^2 + x^4 + x^5 + x^6 + x^10 + x^11`, with coordinates ordered from
  `x^0` to `x^22` (`GolayG j i = coefficient of x^i in x^j g(x)`, `Golay = span of the GolayG j`).
* `C^⊥` is the dual under the binary dot product.
* The target is `|0_G⟩ = 2^{-11/2} ∑_{c ∈ C^⊥} |c⟩` (normalized: `2^{-11/2} = (1/√2)^11`).
* A two-qubit layer is a set of CNOTs on pairwise disjoint pairs of distinct wires
  (`Layer` is a list of pairs of distinct wires, pairwise disjoint, CNOT applied with either
  direction (`Bool`)). Layers are applied in order, with arbitrary single-qubit Clifford gates
  before, between and after (modeled as: the state after the layers equals `|0_G⟩` up to a
  global phase and a product of single-qubit Cliffords; see `Prepares`).
* No auxiliary qubits, no measurements, no postselection: exactly 23 wires.
* The question: does such a preparation exist with at most 44 CNOTs in at most five layers?
-/

namespace OMA.Physics.golay_logical_zero_five_cnot_layers

open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- The 23-qubit Hilbert space, one amplitude per computational basis vector. -/
abbrev State := (Fin 23 → Fin 2) → ℂ

/-- The coefficient vector of `x^j g(x)` as an element of `F_2^23` (coordinate `i` is the
coefficient of `x^i`). -/
def GolayG (j : Fin 12) : Fin 23 → Fin 2 :=
  fun i =>
    let k : ℕ := (i.val + 23 - j.val) % 23
    if k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 10 ∨ k = 11 then 1 else 0

/-- The binary Golay code `C`: the span of the `x^j g(x)`. -/
def Golay : Submodule (ZMod 2) (Fin 23 → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (fun j : Fin 12 => (GolayG j : Fin 23 → ZMod 2)))

/-- The binary dot product of two vectors. -/
def dot (u v : Fin 23 → ZMod 2) : ZMod 2 := ∑ i, u i * v i

/-- The dual code `C^⊥`. -/
def GolayDual : Submodule (ZMod 2) (Fin 23 → ZMod 2) where
  -- the carrier is a set defined by a proposition, decidability is not needed
  carrier := {v | ∀ u ∈ Golay, dot u v = 0}
  zero_mem' := by
    intro u _
    change (∑ i, u i * (0 : Fin 23 → ZMod 2) i) = 0
    simp
  add_mem' := by
    intro a b ha hb u hu
    show (∑ i, u i * (a i + b i)) = 0
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) =>
      (mul_add (u i) (a i) (b i) : u i * (a i + b i) = u i * a i + u i * b i)), Finset.sum_add_distrib]
    have ha' : (∑ i, u i * a i) = 0 := ha u hu
    have hb' : (∑ i, u i * b i) = 0 := hb u hu
    rw [ha', hb', add_zero]
  smul_mem' := by
    intro c a ha u hu
    show (∑ i, u i * (c * a i)) = 0
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => by
      show u i * (c * a i) = c * (u i * a i); ring), ← Finset.mul_sum]
    have ha' : (∑ i, u i * a i) = 0 := ha u hu
    rw [ha', mul_zero]

/-- The logical zero state `|0_G⟩ = 2^{-11/2} ∑_{c ∈ C^⊥} |c⟩`. -/
noncomputable def logicalZero : State :=
  fun v => if ∀ u ∈ Golay, dot u (v : Fin 23 → ZMod 2) = 0 then
    ((Real.sqrt 2 : ℂ))⁻¹ ^ 11 else 0

/-- A layer of CNOTs: pairwise disjoint pairs of distinct wires with a direction flag. -/
def Layer := {L : List (Fin 23 × Fin 23 × Bool) //
    (∀ x ∈ L, x.1 ≠ x.2.1) ∧
    (L.map (fun x => x.1)).Nodup ∧ (L.map (fun x => x.2.1)).Nodup ∧
    ∀ x ∈ L, ∀ y ∈ L, x ≠ y → x.1 ≠ y.1 ∧ x.1 ≠ y.2.1 ∧ x.2.1 ≠ y.1 ∧ x.2.1 ≠ y.2.1}

/-- The number of CNOTs in a circuit (sum over its layers). -/
def cnotCount (layers : List Layer) : ℕ := (layers.map (fun L => L.1.length)).sum

/-- The CNOT gate on two qubits (control `c`, target `t`), acting on the amplitudes. -/
def cnotAmplitude (c t : Fin 23) (v : Fin 23 → Fin 2) (w : Fin 23 → Fin 2) : ℂ :=
  if w = Function.update v t (v c + v t) then 1 else 0

/-- Applying one layer to a state: the layer's CNOTs act on disjoint pairs, so they commute
and the layer is a well-defined permutation of basis vectors (summed over the orders). -/
noncomputable def applyLayer (L : Layer) (ψ : State) : State :=
  fun w => ∑ v, ψ v * if (∀ x ∈ L.1, w =
        if x.2.2 then
          Function.update (Function.update v x.2.1 (v x.1)) x.1 (v x.2.1 + v x.1)
        else
          Function.update (Function.update v x.1 (v x.2.1)) x.2.1 (v x.1)) then 1 else 0

/-- A single-qubit Clifford unitary (a `2 × 2` complex matrix from `⟨H, S⟩`). -/
def IsClifford1 (U : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ w : List (Fin 2), -- a word over generators 0 = H, 1 = S
    U = w.foldl (fun M g => M * (if g = 0 then
        (Matrix.of fun (i j : Fin 2) => if j = 0 then (1 : ℂ) / Real.sqrt 2 else
          if i = 0 then 1 / Real.sqrt 2 else -1 / Real.sqrt 2)
      else Matrix.of fun (i j : Fin 2) => if j = 0 then (1 : ℂ) else
        if i = 0 then 0 else Complex.I)) 1

/-- The circuit prepares `|0_G⟩` from `|0⟩^{⊗23}` with at most five layers, at most 44 CNOTs
and arbitrary single-qubit Cliffords around the layers. -/
def Prepares (layers : List Layer) : Prop :=
  layers.length ≤ 5 ∧ cnotCount layers ≤ 44 ∧
  ∃ (U : Fin 23 → Matrix (Fin 2) (Fin 2) ℂ) (V : Fin 23 → Matrix (Fin 2) (Fin 2) ℂ),
    (∀ i, IsClifford1 (U i)) ∧ (∀ i, IsClifford1 (V i)) ∧
    ∃ φ : ℂ, φ ≠ 0 ∧
      ∀ w, (layers.foldl (fun ψ L => applyLayer L ψ) (fun _ => if ∀ i, w i = 0 then 1 else 0)) w =
        φ * logicalZero w

/-- The question: does such a circuit exist? -/
theorem main : (∃ layers : List Layer, Prepares layers) ∨
    ¬ ∃ layers : List Layer, Prepares layers := by
  sorry

end OMA.Physics.golay_logical_zero_five_cnot_layers
