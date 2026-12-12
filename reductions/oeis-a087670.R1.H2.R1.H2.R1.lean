import OMAReductions.R_oeis_a087670_R1_H2_R1

/-!
The numerator evolves by multiplication by its quotient on division by d.
A loss of coprimality within d updates can be attributed to an earlier
quotient sharing a factor with d. For every depth k, the included residue
count gives exactly φ(d)^(k+1) surviving classes modulo d^(k+1).
-/

namespace OMA.R_oeis_a087670_R1_H2_R1_H2_R1

open OMA.S_oeis_a087670

/-- Detect the first cancellation and count the residue classes for
which none of the first k updates cancels a factor. -/
def H1 : Prop :=
  (∀ d u : ℕ, 1 < d → Nat.Coprime u d →
    (¬ ∀ i ≤ d, Nat.Coprime (((fun v : ℕ => v*(v/d))^[i]) u) d) →
    ∃ t : ℕ, 1 < Nat.gcd d (((fun v : ℕ => v*(v/d))^[t] u)/d)) ∧
  (∀ d k : ℕ, 1 < d →
    Nat.card {r : Fin (d^(k+1)) //
      ∀ i ≤ k, Nat.Coprime (((fun v : ℕ => v*(v/d))^[i]) r.val) d} = d.totient^(k+1))

/-- The remaining reachable numerators pass all of the first d coprimality tests. -/
def H2 : Prop :=
  ∀ d u : ℕ, Odd d → 1 < d → ¬ d.Prime →
    (¬ ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ d = p^e) →
    (∀ i ≤ d, Nat.Coprime (((fun v : ℕ => v*(v/d))^[i]) u) d) →
    (∃ n k : ℕ, 0 < n ∧ b n k = (u : ℚ)/d) →
    ∃ t : ℕ, 1 < Nat.gcd d (((fun v : ℕ => v*(v/d))^[t] u)/d)

theorem main : H1 → H2 → OMA.R_oeis_a087670_R1_H2_R1.H2 := by
  intro prompt remaining d u ho hd hcomp hpower hcop hr
  by_cases hs : ∀ i ≤ d, Nat.Coprime (((fun v : ℕ => v*(v/d))^[i]) u) d
  · exact remaining d u ho hd hcomp hpower hs hr
  · exact prompt.1 d u hd hcop hs

end OMA.R_oeis_a087670_R1_H2_R1_H2_R1
