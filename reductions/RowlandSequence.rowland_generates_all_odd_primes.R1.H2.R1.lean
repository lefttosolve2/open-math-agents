import OMAReductions.R_RowlandSequence_rowland_generates_all_odd_primes_R1

-- Reduction RowlandSequence.rowland_generates_all_odd_primes.R1.H2.R1 of step RowlandSequence.rowland_generates_all_odd_primes.R1.H2
-- Credit: @Oceanswave

/-!
# Prime-Multiple Divisibility and Coprimality Reduction of Rowland's Conjecture (`RowlandSequence`)

Eliminates `RowlandSequence.rowlandDiff`, `ℕ`-subtraction `a(n) - a(n - 1)`, and the redundant
`Odd p` hypothesis from `OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1.H2`: tightens
`13 < p` to `17 ≤ p`, restricts candidate indices `n` to multiples `n = m * p` (`1 ≤ m`), and
decomposes `Nat.gcd (m * p) (rowlandSeq (m * p - 1)) = p` equivalently into exact divisibility
`p ∣ rowlandSeq (m * p - 1)` together with coprimality `Nat.Coprime m (rowlandSeq (m * p - 1) / p)`.
-/

namespace OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1_H2_R1

def H1 : Prop :=
  (∀ p : ℕ, p.Prime → 17 ≤ p →
    ∃ m : ℕ, 1 ≤ m ∧
      p ∣ RowlandSequence.rowlandSeq (m * p - 1) ∧
      Nat.Coprime m (RowlandSequence.rowlandSeq (m * p - 1) / p)) →
  (∀ p : ℕ, p.Prime → Odd p → 13 < p → ∃ n : ℕ, 2 ≤ n ∧ RowlandSequence.rowlandDiff n = p)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 17 ≤ p →
    ∃ m : ℕ, 1 ≤ m ∧
      p ∣ RowlandSequence.rowlandSeq (m * p - 1) ∧
      Nat.Coprime m (RowlandSequence.rowlandSeq (m * p - 1) / p)

theorem main : H1 → H2 → OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_RowlandSequence_rowland_generates_all_odd_primes_R1_H2_R1
