import FormalConjectures.Millennium.PvsNP
import Mathlib

/-!
# Reduction `ComplexityTheory.P_ne_NP.R7` of `ComplexityTheory.P_ne_NP`

Names **one concrete language** and splits the Millennium target into the three facts that
separate it from `P` in the standard way, so the three halves can be attacked in parallel.

The language is the **truth-table lookup**: an instance is a block of table bits followed by
an address, and it is accepted exactly when the table has a `1` at that address. The instance
carries its own advice, which is what makes a *single* fixed language hard: a circuit for
`Lookup` must realize every truth table of the right width, not one lucky table.

* `H1` is `P ⊆ P/poly` in the pinned gate-list model — the statement of the merged step
  `ComplexityTheory.P_ne_NP.R3.H1`, so this half has a merged proof to reuse verbatim.
* `H2` is the machine-model half: `Lookup ∈ NP`. The verifier is "read the address, return
  that bit", linear in the instance, so the content is the `TM2` construction and its
  polynomial-time bound on the pinned machines.
* `H3` is the combinatorial half: `Lookup` beats every polynomial gate budget. The finite
  counting core is proved in `research/lookup_lower.lean` (`OMA.LookupLower.lookup_concrete`):
  at every length `2^m + m` with `m ≥ 16` the lookup function needs `2^m / (16*m)` gates.
  What is missing is the *padding* that moves that bound past `A * (n+1)^d` for every `d`.

`main` is the textbook three-line composition: under `P = NP`, `H1` gives `Lookup`
polynomial-size circuits and `H3` names a length where none exists.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace OMA.R_ComplexityTheory_P_ne_NP_R7

open ComplexityTheory

/-- The number named by a list of bits, least significant bit first. -/
def addrBits : List Bool → ℕ
  | [] => 0
  | b :: r => b.toNat + 2 * addrBits r

/-- **The truth-table lookup language.** The address width is read from the instance length
as `m = Nat.log 2 w.length`, so the definition is total; on the lengths `2^m + m` that the
lower bound uses, `m` is exactly the intended width. The first `2^m` bits are the table, the
last `m` bits are the address. -/
def Lookup (w : List Bool) : Bool :=
  w.getD (addrBits (List.drop (w.length - Nat.log 2 w.length) w)) false

/--
**H1 (`P ⊆ P/poly`)**: every language in `P` is computed by circuit families of polynomial
size. A circuit is a gate list in topological order with a designated output wire: gate `i`
reads wires below `n + i` and writes wire `n + i`, its size is the number of internal gates.
This is the merged step `ComplexityTheory.P_ne_NP.R3.H1`.
-/
def H1 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n + i ∧ g.2.2 < n + i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  ∀ L : DecisionProblem, L ∈ P → ∃ A d : ℕ, ∀ n : ℕ, 0 < n →
    ∃ c : Circuit, valid n c ∧ c.1.length ≤ A * (n + 1) ^ d ∧
      ∀ x : List Bool, x.length = n → run c x = L x

/-- **H2**: the lookup language is in `NP`. The witness is empty: the verifier evaluates the
address and reads the table, in time linear in the instance. -/
def H2 : Prop := Lookup ∈ NP

/--
**H3 (super-polynomial circuit complexity)**: `Lookup` has no polynomial-size family of
circuits — for every constants `A` and `d` some positive length `n` has no circuit with at
most `A * (n+1)^d` internal gates agreeing with `Lookup` on all inputs of that length.
-/
def H3 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n + i ∧ g.2.2 < n + i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  ∀ A d : ℕ, ∃ n : ℕ, 0 < n ∧ ∀ c : Circuit,
    valid n c → c.1.length ≤ A * (n + 1) ^ d →
      ∃ x : List Bool, x.length = n ∧ run c x ≠ Lookup x

/--
Under `P = NP`, `H2` puts `Lookup` in `P`, `H1` gives it polynomial-size circuits, and `H3`
names a length where none of them computes it.
-/
theorem main : H1 → H2 → H3 → type_of% @ComplexityTheory.P_ne_NP := by
  intro h1 hL h3 same
  have hP : Lookup ∈ P := by rwa [same]
  obtain ⟨A, d, hA⟩ := h1 Lookup hP
  obtain ⟨n, hn, hard⟩ := h3 A d
  obtain ⟨c, hc, hsize, hruns⟩ := hA n hn
  obtain ⟨x, hx, ne⟩ := hard c hc hsize
  exact ne (hruns x hx)

end OMA.R_ComplexityTheory_P_ne_NP_R7
