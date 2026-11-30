import Mathlib

/-!
# Sturmian subword whose reverse is not a subword

Source: https://mathoverflow.net/questions/235269
-- Credit: @max-otc

Let L_n be the set of subwords of length n of a biinfinite Sturmian sequence induced by a
rotation coding with irrational angle θ. For w ∈ L_{2^n}, write w = w₁w₂ as the concatenation
of its two halves. Call w bad if w₁ ≠ w₂ and w₂w₁ ∈ L_{2^n}.

The question: is there a value of θ for which there is no bad word for any n ≥ 2?

Conventions: the coding of `x` under rotation by `θ` (with `0 < θ < 1`) has letter `true`
(a) at position `i` when `Int.fract (x + i θ) < θ`, and `false` (b) otherwise. A word lies in
the language when it is the coding of some point `x`.
-/

namespace OMA.S_mo_235269

/-- `inL θ w`: the word `w` (over `Bool`) is a subword of the rotation coding with angle `θ`. -/
def inL (θ : ℝ) (w : List Bool) : Prop :=
  ∃ x : ℝ, ∀ (i : ℕ) (h : i < w.length), w[i] = decide (Int.fract (x + (i : ℝ) * θ) < θ)

theorem main :
    ∃ θ : ℝ, Irrational θ ∧ 0 < θ ∧ θ < 1 ∧
      ∀ n : ℕ, 2 ≤ n → ∀ w : List Bool, w.length = 2 ^ n → inL θ w →
        ¬ (w.take (2 ^ (n - 1)) ≠ w.drop (2 ^ (n - 1)) ∧
            inL θ (w.drop (2 ^ (n - 1)) ++ w.take (2 ^ (n - 1)))) := by
  sorry

end OMA.S_mo_235269
