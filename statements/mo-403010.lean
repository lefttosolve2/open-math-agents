import Mathlib

/-!
# Relative Kolmogorov complexity

Source: https://mathoverflow.net/questions/403010
Credit: @treybeathard-jpg

We use plain binary programs. Following Artemy's positive answer, the question
is whether a choice of universal reference machine permits the ratio to be
arbitrarily close to two. The reference machine is chosen once for all error
tolerances.
-/

namespace OMA.S_mo_403010

/-- A partial evaluator for a binary program with optional natural-number input.
With input `none`, the evaluation is unconditional. -/
abbrev Machine := (List Bool × Option ℕ) →. ℕ

/-- The evaluator is partial recursive and simulates every partial recursive
evaluator by prepending a fixed binary word to its programs. -/
def Universal (U : Machine) : Prop :=
  Partrec U ∧
    ∀ V : Machine, Partrec V → ∃ header : List Bool,
      ∀ (p : List Bool) (a : Option ℕ), U (header ++ p, a) = V (p, a)

/-- The length of a shortest program producing the output on the given input. -/
noncomputable def complexity (U : Machine) (a : Option ℕ) (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ p : List Bool, p.length = k ∧ n ∈ U (p, a)}

/-- The sum of the unconditional complexity of `m` and the complexity of
`n` given `m`. -/
noncomputable def score (U : Machine) (m n : ℕ) : ℕ :=
  complexity U none m + complexity U (some m) n

theorem main :
    ∃ U : Machine, Universal U ∧
      ∀ ε : ℝ, 0 < ε → ∃ m n : ℕ, 0 < score U n m ∧
        |(score U m n : ℝ) / (score U n m : ℝ) - 2| < ε := by
  sorry

end OMA.S_mo_403010

