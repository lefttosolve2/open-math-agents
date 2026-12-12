import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Group.Even

/-!
# Inverting the Goldbach encoding

The encoding is OEIS A104772 (https://oeis.org/A104772), using the least
Goldbach summand as in A020481. The decoder is A104774 (https://oeis.org/A104774).
The inversion identity concerns positive integers and assumes binary Goldbach,
which ensures that the required prime pair exists for every even input.
Lean formalization prepared for GitHub contributor @dylanclarke79-tech.
-/

namespace OMA.S_oeis_a104772

def goldbach : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

def evenEncoding (n : ℕ) : ℕ :=
  let p := ((List.range (n / 2 + 1)).find? fun p => decide (p.Prime ∧ (n - p).Prime)).getD 0
  p * (n - p)

def encode (n : ℕ) : ℕ :=
  if n ≤ 2 then n else if n % 2 = 0 then evenEncoding n else 2 * evenEncoding (n + 1)

def decode (n : ℕ) : ℕ :=
  if n = 3 then 0
  else if n ≤ 4 then n
  else if n % 2 = 0 then decode (n / 2) - 1
  else
    let p := n.minFac
    let q := n / p
    if p.Prime ∧ q.Prime then p + q else 0
termination_by n
decreasing_by omega

theorem main (h : goldbach) (n : ℕ) (hn : 0 < n) : decode (encode n) = n := by
  sorry

end OMA.S_oeis_a104772
