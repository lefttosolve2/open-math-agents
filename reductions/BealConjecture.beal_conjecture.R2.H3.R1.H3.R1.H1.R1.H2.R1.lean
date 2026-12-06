import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H3.R1.H1.R1.H2.R1 of step BealConjecture.beal_conjecture.R2.H3.R1.H3.R1.H1.R1.H2
-- Credit: @Anthial

/-!
# Reduction of the parity-window wall (k > 3 branch)

Step H2 (of reduction `BealConjecture.beal_conjecture.R2.H3.R1.H3.R1.H1.R1`)
says: for coprime odd `a, b` with `a % 8 + b % 8 = 8` and ordered primes
`2 < p < q` outside `(3,5)`, `(3,7)`, one has `a^p + b^q ≠ 2^k` for `3 < k`.

Split on `k`:

* `H1` — the window `3 < k < 6`: fully elementary. `1 < a`, odd `a` give
  `3 ≤ a`, and `2 < p` gives `27 ≤ 3^3 ≤ a^p`; symmetrically `27 ≤ b^q`,
  so `54 ≤ a^p + b^q`, while `k < 6` forces `2^k ≤ 32`.
* `H2` — the branch `6 ≤ k`: the published wall proper (Chen–Siksek,
  "Perfect powers expressible as sums of two cubes", Theorem 1(I);
  Darmon–Merel, "Winding quotients and some variants of Fermat's Last
  Theorem", Main Theorem 3).
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ {a b p q k : Nat}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 →
    Nat.gcd a b = 1 → a % 8 + b % 8 = 8 →
    2 < p → p < q → Nat.Prime p → Nat.Prime q → 3 < k → (p ≠ 3 ∨ q ≠ 5) →
    (p ≠ 3 ∨ q ≠ 7) → k < 6 → a ^ p + b ^ q ≠ 2 ^ k

def H2 : Prop :=
  ∀ {a b p q k : Nat}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 →
    Nat.gcd a b = 1 → a % 8 + b % 8 = 8 →
    2 < p → p < q → Nat.Prime p → Nat.Prime q → 3 < k → (p ≠ 3 ∨ q ≠ 5) →
    (p ≠ 3 ∨ q ≠ 7) → 6 ≤ k → a ^ p + b ^ q ≠ 2 ^ k

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 a b p q k ha hb hoa hob hc hab hp hpq hpp hqp hk h35 h37
  by_cases hk6 : k < 6
  · exact h1 ha hb hoa hob hc hab hp hpq hpp hqp hk h35 h37 hk6
  · have hk6' : 6 ≤ k := by omega
    exact h2 ha hb hoa hob hc hab hp hpq hpp hqp hk h35 h37 hk6'

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1_H2_R1
