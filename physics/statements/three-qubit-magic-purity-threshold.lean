import Mathlib

/-!
# Sharp purity threshold for three-qubit stabilizer states

Source: https://lefttosolve.com/physics/p/three-qubit-magic-purity-threshold
Credit: @theopavlove

The Hilbert space is `(ℂ²)^{⊗3}`, realised as matrices indexed by `QIdx = (Fin 2 × Fin 2) × Fin 2`
(one index per qubit); `QIdx` has eight elements, so these are `8 × 8` complex matrices.

A three-qubit Pauli operator is a tensor product of one single-qubit Pauli operator per qubit.
`pauliQubit 0 1 2` are `X`, `Y`, `Z` and `pauliQubit 3` is the identity; every `gen t` is a
Hermitian unitary involution. The *sign* matters: `Z` is the representative of its class in the
Pauli group, but `-Z` is an equally good Pauli operator, and for instance `|1⟩` is the `+1`
eigenstate of `-Z` and the `-1` eigenstate of `Z`. Stabilizer states are therefore indexed by
*signed* generators `SGen = Bool × Gen`, where `sgen u` is `gen u.2` or its negative.

For three pairwise commuting Hermitian Pauli operators `u₁ u₂ u₃` the projector onto the
simultaneous `+1` eigenspace is `(1 + u₁)(1 + u₂)(1 + u₃) / 8`. Since the eight-dimensional
space is spanned by the simultaneous eigenspaces of three commuting involutions, that projector
has trace `dim / 8`; it is the rank-one projector onto a pure stabilizer state exactly when the
trace is `1`. For commuting involutions this happens exactly when the three generators are
independent modulo `±1` and the group they generate does not contain `-I`. (If the group contains
`-I` then `(1+u₁)(1+u₂)(1+u₃)/8 = 0` because the only vector fixed by `u₁, u₂, u₃` would also be
negated by `u₁u₂u₃`; a dependence makes the eigenspace at least two dimensional. Conversely,
independence without `-I` gives a one-dimensional eigenspace.)

The parametric family `stabProj u₁ u₂ u₃` over the `2 · 4³ = 128` signed generators, restricted to
the valid triples `ValidGen`, is exactly `S₃`: it consists of rank-one projectors onto pure
stabilizer states, and it has `1080 = 2³ · 3 · 5 · 9` elements, which is the number of pure
three-qubit stabilizer states `2ⁿ ∏_{k=1}^{n} (2ᵏ + 1)` for `n = 3`.

`STAB₃` is the convex hull of that set, written as all weighted averages `∑ w t • stabProj t`
with `w ≥ 0`, `∑ w = 1`, supported on valid triples.

The claim is the three-qubit case of Conjecture 1 of Liu, Haug, Ye, Liu and Roth
(arXiv:2512.16777): every density matrix `ρ` (Hermitian, positive semidefinite, trace `1`) with
purity `Tr ρ² ≤ 2/15` lies in `STAB₃`. Since `Tr ρ² = 1/8 + ‖ρ - I/8‖²` for a density matrix,
the bound `2/15` is `1/8 + r₃²` with `r₃ = 1/√120`, so this is the statement that the
ball of Hilbert-Schmidt radius `r₃` around `I/8` lies inside `STAB₃`. (The companion upper bound,
that no larger ball is contained, is Theorem 5 of the same paper and is not part of this
statement; only the containment is conjectural in dimension three.)
-/

noncomputable section

open Matrix

namespace OMA.S_three_qubit_magic_purity_threshold

/-- The eight-dimensional index set of `(ℂ²)^{⊗3}`, one `Fin 2` per qubit. -/
abbrev QIdx : Type := (Fin 2 × Fin 2) × Fin 2

/-- The single-qubit Pauli operators `X, Y, Z`, and the identity, in that order. -/
def pauliQubit : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![(0 : ℂ), 1; 1, 0]
  | 1 => !![(0 : ℂ), -Complex.I; Complex.I, 0]
  | 2 => !![(1 : ℂ), 0; 0, -1]
  | _ => 1

/-- A three-qubit Pauli operator: one single-qubit Pauli operator per qubit. -/
def pauli3 (a b c : Fin 4) : Matrix QIdx QIdx ℂ :=
  kronecker (kronecker (pauliQubit a) (pauliQubit b)) (pauliQubit c)

/-- An unsigned generator: a three-qubit Pauli operator, recorded by its three single-qubit factors. -/
abbrev Gen : Type := Fin 4 × (Fin 4 × Fin 4)

/-- The matrix of an unsigned generator. -/
def gen (t : Gen) : Matrix QIdx QIdx ℂ := pauli3 t.1 t.2.1 t.2.2

/-- A signed generator: a three-qubit Pauli operator together with a global sign.

The sign cannot be dropped. `sgen (true, t) = gen t` and `sgen (false, t) = -gen t` are different
Hermitian Pauli operators, and a pure stabilizer state is the `+1` eigenstate of one of them only.
For example the single-qubit state `|1⟩` is the `+1` eigenstate of `-Z`, not of `Z`; using the `64`
unsigned representatives alone would produce only `513` of the `1080` pure three-qubit stabilizer
states. -/
abbrev SGen : Type := Bool × Gen

/-- The matrix of a signed generator. -/
def sgen (u : SGen) : Matrix QIdx QIdx ℂ := if u.1 then gen u.2 else -gen u.2

/-- The candidate stabilizer projector of three signed generators: the product of their `+1`
eigenspace projectors. -/
def stabProj (u₁ u₂ u₃ : SGen) : Matrix QIdx QIdx ℂ :=
  ((1 + sgen u₁) * (1 + sgen u₂) * (1 + sgen u₃)) / 8

/-- Hermitian: `ρ = ρᴴ`. -/
def Hermitian (M : Matrix QIdx QIdx ℂ) : Prop := Mᴴ = M

/-- Positive semidefinite: `⟨x, M x⟩ ≥ 0` for every `x`, the real part of the Hermitian form. -/
def PosSemi (M : Matrix QIdx QIdx ℂ) : Prop :=
  ∀ x : QIdx → ℂ, 0 ≤ (star x ⬝ᵥ (M.mulVec x)).re

/-- Admissible generators: pairwise commuting, and the projection has trace `1`, i.e. the group
they generate has order eight and does not contain `-I`, so their `+1` eigenspace is one
dimensional and the projection is the rank-one projector onto a pure stabilizer state. -/
def ValidGen (u₁ u₂ u₃ : SGen) : Prop :=
  sgen u₁ * sgen u₂ = sgen u₂ * sgen u₁ ∧
  sgen u₁ * sgen u₃ = sgen u₃ * sgen u₁ ∧
  sgen u₂ * sgen u₃ = sgen u₃ * sgen u₂ ∧
  (stabProj u₁ u₂ u₃).trace = 1

/-- The three-qubit purity threshold: every density matrix of purity at most `2/15` is a convex
combination of pure three-qubit stabilizer states. -/
theorem main :
    ∀ ρ : Matrix QIdx QIdx ℂ,
      Hermitian ρ → PosSemi ρ → ρ.trace = 1 →
      ((ρ * ρ).trace).re ≤ 2 / 15 →
      ∃ w : SGen × SGen × SGen → ℝ,
        (∀ t, 0 ≤ w t) ∧
        (∑ t : SGen × SGen × SGen, w t) = 1 ∧
        (∀ t : SGen × SGen × SGen, w t ≠ 0 → ValidGen t.1 t.2.1 t.2.2) ∧
        ρ = ∑ t : SGen × SGen × SGen, w t • stabProj t.1 t.2.1 t.2.2 := by
  sorry

end OMA.S_three_qubit_magic_purity_threshold
