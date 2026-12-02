import Mathlib

/-!
# State complexity of deciding blank-tape halting

Source: https://mathoverflow.net/questions/338447 (Dmitry Krachun).

The source does not specify a machine model or a table encoding. We fix the
single-tape Mathlib TM0 model with three tape symbols and initial label zero.
At state bound `n + 1`, the tables are all machines on those labels; unused
labels may be filled with halting transitions. The decider uses the same
tape alphabet. The width, symbol encoding, and answer decoding are fixed
independently of the bound. The input is the serialized transition table.
The final output tape indicates the answer in its second block.

The least number of decider labels grows linearly in the state bound. In
particular no exponential lower bound holds for this choice of model and
encoding.
-/

open Turing Turing.PartrecToTM2 Filter

namespace MO338447

abbrev Alphabet := Fin 3

abbrev BlankMachine (n : ℕ) := TM0.Machine Alphabet (Fin (n + 1))

inductive ClockStack
  | left
  | right
  | ticks
  | input
deriving DecidableEq

abbrev ClockSymbols (Γ Δ : Type) : ClockStack → Type
  | .left | .right => Γ
  | .ticks | .input => Δ

abbrev InterpreterStacks := ClockStack ⊕ K'

abbrev InterpreterSymbols : InterpreterStacks → Type
  | .inl k => ClockSymbols Alphabet Γ' k
  | .inr _ => Γ'

abbrev InterpreterTapeSymbol := TM2to1.Γ' InterpreterStacks InterpreterSymbols

namespace BoundedInterpreter

abbrev Symbol := Fin 3

abbrev Operation := Bool ⊕ Symbol

abbrev Entry := Option (ℕ × Operation)

abbrev Table := List (List Entry)

/-- Encode an actual finite-state Mathlib plan as an ordinary list of rows. -/
def encodeOperation : TM0.Stmt Symbol → Operation
  | .move .left => .inl false
  | .move .right => .inl true
  | .write s => .inr s

def encodeTable {n : ℕ} (M : TM0.Machine Symbol (Fin (n + 1))) : Table :=
  List.ofFn fun q => List.ofFn fun a =>
    (M q a).map fun p => (p.1.val, encodeOperation p.2)

end BoundedInterpreter

open BoundedInterpreter

/-- Use the two ternary tape symbols 0 and 1 for the binary alphabet. -/
def binarySymbol : PointedMap Bool Alphabet :=
  ⟨fun b => if b then 1 else 0, rfl⟩

def readBinarySymbol : PointedMap Alphabet Bool :=
  ⟨fun a => decide (a = 1), rfl⟩

def decodeBlock {Γ : Type} {w : ℕ} (dec : List.Vector Bool w → Γ)
    (bits : ListBlank Bool) (i : ℕ) : Γ :=
  dec (List.Vector.ofFn fun j => bits.nth (i*w+j.val))

def decisionStack : InterpreterStacks := .inl .ticks

/-- Encode one transition table using the fixed-width tape-symbol code. -/
def encodeClockedTable {n w : ℕ} (enc : InterpreterTapeSymbol → List.Vector Bool w)
    (m : BlankMachine n) : List Bool :=
  (TM2to1.trInit decisionStack
    (trList [Encodable.encode (encodeTable m) + 1])).flatMap fun a => (enc a).toList

/-- Read the decision from the second block of the output tape. -/
def decodeClockedAnswer {w : ℕ} (dec : List.Vector Bool w → InterpreterTapeSymbol)
    (out : ListBlank Bool) : Bool :=
  ((decodeBlock dec out 1).2 decisionStack).isSome

def encodeTernaryTable {w n : ℕ} (enc : InterpreterTapeSymbol → List.Vector Bool w)
    (M : BlankMachine n) : List Alphabet :=
  (encodeClockedTable enc M).map binarySymbol

def decodeTernaryAnswer {w : ℕ} (dec : List.Vector Bool w → InterpreterTapeSymbol)
    (L : ListBlank Alphabet) : Bool :=
  decodeClockedAnswer dec (L.map readBinarySymbol)

open scoped Classical in
/-- The supplied machine decides the fixed input and output formats on every
legal table of the specified size. -/
def CorrectOracle {Λ : Type} [Inhabited Λ] {w : ℕ} (n : ℕ)
    (D : TM0.Machine Alphabet Λ) (enc : InterpreterTapeSymbol → List.Vector Bool w)
    (dec : List.Vector Bool w → InterpreterTapeSymbol) : Prop :=
  ∀ M : BlankMachine n, ∃ out ∈ TM0.eval D (encodeTernaryTable enc M),
    decodeTernaryAnswer dec out = decide (TM0.eval M []).Dom

open scoped Classical in
/-- A decider with exactly `m` state labels for all `n+1`-label input machines. -/
def feasibleTernarySize {w : ℕ}
    (enc : InterpreterTapeSymbol → List.Vector Bool w)
    (dec : List.Vector Bool w → InterpreterTapeSymbol) (n m : ℕ) : Prop :=
  ∃ q : ℕ, q + 1 = m ∧ ∃ D : BlankMachine q, CorrectOracle n D enc dec

end MO338447

namespace OMA.S_mo_338447

open MO338447

theorem main :
    ∃ (w : ℕ) (enc : InterpreterTapeSymbol → List.Vector Bool w)
      (dec : List.Vector Bool w → InterpreterTapeSymbol),
      enc default = List.Vector.replicate w false ∧ (∀ a, dec (enc a) = a) ∧
      ∃ s : ℕ → ℕ, (∀ n, IsLeast {m | feasibleTernarySize enc dec n m} (s n)) ∧
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ (s n : ℝ) ∧ (s n : ℝ) ≤ C * n := by
  sorry

end OMA.S_mo_338447
