import Mathlib

/-!
# A generalized converse of Lucas's primality criterion

Source:
https://mathoverflow.net/questions/373497/prove-that-there-are-no-composite-integers-n-am1-such-that-m-phin

Let `n = a * m + 1`, where `a` is positive and `m > 1`.  Let `p` be the
least prime divisor of `m`.  If `a < p` and `m ∣ φ(n)`, then `n` is prime.

The source explicitly notes that taking `a = 1` gives Lucas's converse of
Fermat's little theorem, so the formalization keeps `0 < a` rather than
replacing it by the stronger hypothesis `1 < a`.
-/

namespace OMA.S_mo_373497

/-- If `n = a*m + 1`, `a < p` for the least prime divisor `p` of `m > 1`,
and `m` divides `φ(n)`, then `n` is prime. -/
theorem main :
    ∀ a m n p : ℕ,
      0 < a → 1 < m → n = a * m + 1 →
      p.Prime → p ∣ m → (∀ q : ℕ, q.Prime → q ∣ m → p ≤ q) →
      a < p → m ∣ Nat.totient n →
      n.Prime := by
  sorry

end OMA.S_mo_373497
