import Mathlib.Logic.Basic

/-!
# OEIS A203077: the proposed uniform displacement bound of six

Source: https://oeis.org/A203077. Sequence by Zak Seidov, December 29, 2011.
The entry records a proposed displacement bound; Wilson supplied the Mathematica program.
No claim about the separately stated asymptotic observation is made here.
Credit: @Riccardo-Trezzi (Riccardo Trezzi), with OpenAI Codex.

Each term is the least unused positive integer whose sum of squares with the
preceding term is odd and composite. The initial term is 1 (one-based indexing).
The target formalizes only the finite numerical bound proposed in the comment.
Its additional asymptotic observation is outside this target.
-/

namespace OMA.S_oeis_a203077

def sumSquares (x y : Nat) : Nat := x*x + y*y

def OddComposite (s : Nat) : Prop :=
  s % 2 = 1 ∧ ∃ u v : Nat, 2 ≤ u ∧ 2 ≤ v ∧ s = u*v

/-- A finite greedy prefix with length `n`, final term `p`, and used set `U`. -/
inductive Prefix : Nat → Nat → (Nat → Prop) → Prop where
  | first : Prefix 1 1 (fun k => k = 1)
  | step {n p x : Nat} {U : Nat → Prop} :
      Prefix n p U → 0 < x → ¬ U x → OddComposite (sumSquares p x) →
      (∀ k, 0 < k → k < x → ¬ U k → ¬ OddComposite (sumSquares p k)) →
      Prefix (n+1) x (fun k => U k ∨ k = x)


def uniformBound : Prop :=
  ∀ (n p : Nat) (U : Nat → Prop), Prefix n p U → p ≤ n+6 ∧ n ≤ p+6


/-- Every term stays within six of its one-based index, as proposed in the OEIS comment. -/
theorem main : uniformBound := by
  sorry

end OMA.S_oeis_a203077
