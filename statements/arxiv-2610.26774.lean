import Mathlib

/-!
# Disjointness of shifted simple-summand weights

Prakash Belkale and Najmuddin Fakhruddin, *Weights of KZ motives and quantum groups*,
Lemma A.1.
https://arxiv.org/abs/2610.26774

The set of weights S uses the paper's step-two progressions for the quotient and remainder
of the weights in base κ. The upper bound on the remainder progression changes when the sum
of remainders reaches κ. Away from N₀, the paper's shift u carries a weight in S(a,b) outside
S(u(a),u(b)).
-/

namespace OMA.S_arxiv_2610_26774

def gap (a b : ℕ) : ℕ := max a b - min a b

def shifted (κ a : ℕ) : ℕ :=
  if a % κ = κ - 1 then a else (a / κ + 1) * κ + (κ - 2 - a % κ)

def summandWeights (κ a b : ℕ) : Set ℕ :=
  {c | ∃ q r : ℕ,
    gap (a / κ) (b / κ) ≤ q ∧ q ≤ a / κ + b / κ ∧
    q % 2 = (a / κ + b / κ) % 2 ∧
    gap (a % κ) (b % κ) ≤ r ∧ r % 2 = (a % κ + b % κ) % 2 ∧
    (if a % κ + b % κ < κ then r ≤ a % κ + b % κ
      else r + a % κ + b % κ + 4 ≤ 2 * κ) ∧
    c = q * κ + r}

theorem main : ∀ (κ a b c : ℕ) (hκ : 2 ≤ κ)
    (ha : a % κ ≠ κ - 1) (hb : b % κ ≠ κ - 1) (hc : c % κ ≠ κ - 1)
    (h : c ∈ summandWeights κ a b),
    shifted κ c ∉ summandWeights κ (shifted κ a) (shifted κ b) := by
  sorry

end OMA.S_arxiv_2610_26774
