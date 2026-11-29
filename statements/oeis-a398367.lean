import Mathlib

/-!
# Both phase limits of the trampled carousel

Source: https://oeis.org/A398367 (Javier Alejandro Cabrera Otten).

Index the writes from zero, so `writtenAt 0` is the source's first term.
The two sequences of start indices partition the writes into nonempty
maximal runs of ones and their following runs of values greater than one.
The outer index in the source series is the modulus minus two.
-/

namespace OMA.S_oeis_a398367

open Finset Filter
open scoped Topology

structure State where
  cells : Array ℕ
  position : ℕ
  deriving Inhabited

structure Write where
  value : ℕ
  next : State
  crossed : Bool
  deriving Inhabited

def initial : State := ⟨#[0], 0⟩

/-- Append one fresh cell, increment the visited cell, and move backward
by the amount written in the resulting circle. -/
def step (s : State) : Write :=
  let grown := s.cells.push 0
  let value := grown[s.position]! + 1
  let cells := grown.set! s.position value
  let next := (((s.position : ℤ) - value) % (cells.size : ℤ)).toNat
  ⟨value, ⟨cells, next⟩, decide (s.position < value)⟩

def trace : ℕ → State × Array Write
  | 0 => ⟨initial, #[]⟩
  | n + 1 =>
    let previous := trace n
    let write := step previous.1
    ⟨write.next, previous.2.push write⟩

/-- Zero-based value of the next literal write. -/
def writtenAt (n : ℕ) : ℕ := (step (trace n).1).value

/-- The source's sum over moduli at least two, with a triangular interval
of exponents for each modulus. The outer index is the modulus minus two. -/
noncomputable def groupedSourceSeries (x : ℝ) : ℝ :=
  ∑' m : ℕ, (1 / ((m+2 : ℕ) : ℝ)) *
    ∑ t ∈ Ico ((m+2).choose 2) ((m+3).choose 2), (1+x)⁻¹ ^ t

theorem main :
    ∃ start large : ℕ → ℕ, start 0 = 0 ∧
      (∀ k, start k < large k ∧ large k < start (k+1)) ∧
      (∀ k n, start k ≤ n → n < large k → writtenAt n = 1) ∧
      (∀ k n, large k ≤ n → n < start (k+1) → 1 < writtenAt n) ∧
      ∃ x : ℝ, 0 < x ∧ x = groupedSourceSeries x ∧
        (∀ y > 0, y = groupedSourceSeries y → y = x) ∧
        Tendsto (fun k => (((large (k+1) - start (k+1) : ℕ) : ℝ) /
          (large k - start k : ℕ))) atTop (𝓝 (1+x)) ∧
        Tendsto (fun k => (∑ n ∈ Ico (large k) (start (k+1)), (writtenAt n : ℝ)) /
          (start (k+1) - large k : ℕ)) atTop (𝓝 (1/x^2)) := by
  sorry

end OMA.S_oeis_a398367
