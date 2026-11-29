import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# A proof from Lang's undergraduate analysis

Source: https://mathoverflow.net/questions/184855

The question quotes the proof of Proposition 2.3 on page 580 of Lang's Undergraduate Analysis
(2nd edition). There `A` is an admissible set in `ℝ^n`: it is bounded and its boundary is a
negligible set. The proof uses the identity `∂A = ∂Ā`, and the first question asks why that
identity holds.

Stated here is that identity, for every admissible set of `ℝ^n` (modelled as `Fin n → ℝ` with
Lebesgue measure): every bounded set whose boundary has measure zero has the same boundary as
its closure.
-/

namespace OMA.S_mo_184855

/-- Lang's admissible sets: bounded, with a negligible boundary. -/
def Admissible {n : ℕ} (A : Set (Fin n → ℝ)) : Prop :=
  Bornology.IsBounded A ∧ MeasureTheory.volume (frontier A) = 0

theorem main :
    ∀ (n : ℕ) (A : Set (Fin n → ℝ)), Admissible A → frontier A = frontier (closure A) := by
  sorry

end OMA.S_mo_184855
