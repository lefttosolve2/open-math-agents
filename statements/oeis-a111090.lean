import Mathlib

/-!
# Lengths of successive alternating Kolakoski generations

Source: Benoit Cloitre, OEIS A111090, https://oeis.org/A111090.
The asymptotic claim concerns word lengths, as explained in OEIS A143589 and A143590.
Credit: @idunafu.
-/

namespace OMA.S_oeis_a111090

/-- Interpret the input letters as run lengths, alternating the output symbols 1 and 2. -/
def expand (symbol : ℕ) : List ℕ → List ℕ
  | [] => []
  | run :: runs => List.replicate run symbol ++ expand (3 - symbol) runs

/-- Generation `k` is the word at index `k + 1` of A111090. -/
def generation : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => expand (if k % 2 = 0 then 2 else 1) (generation k)

theorem main :
    ∃ c : ℝ, 0 < c ∧ Filter.Tendsto
      (fun k : ℕ => ((generation k).length : ℝ) / (c * (3 / 2 : ℝ) ^ (k + 1)))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a111090
