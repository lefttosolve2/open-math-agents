import Mathlib

/-!
# A379460: column 0 of Kurkov's array is A006351

Source: https://oeis.org/A379460 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

The array is `A(n,k) = A(n,k-1) + (k+1)*(A(n-1,k) + A(n-1,k+1))` with
`A(n,0) = A(n-1,0) + A(n-1,1)` and `A(0,k) = 1`.

Conjecture (stated in the entry): `A(n,0) = A006351(n+1)`.

`A006351(m)` is the number of series-parallel networks with `m` labeled edges. We use the
characterization from that entry (Kruchinin, Bala): its e.g.f. `B(x) = Sum_{m>=1} A006351(m) x^m/m!`
satisfies `B(0) = 0` and `B'(x) = (1 + B(x)) / (1 - B(x))`. We state it with formal power series
over `ℚ`: such a `B` exists, and for every such `B`, `A(n,0) = (n+1)! * [x^(n+1)] B`.
-/

namespace OMA.S_oeis_a379460

open PowerSeries Nat

/-- Kurkov's array `A(n,k)`. -/
def A : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, 0 => A n 0 + A n 1
  | n + 1, k + 1 => A (n + 1) k + (k + 2) * (A n (k + 1) + A n (k + 2))

theorem main :
    (∃ B : PowerSeries ℚ, constantCoeff B = 0 ∧ (1 - B) * d⁄dX ℚ B = 1 + B) ∧
    ∀ B : PowerSeries ℚ, constantCoeff B = 0 → (1 - B) * d⁄dX ℚ B = 1 + B →
      ∀ n : ℕ, (A n 0 : ℚ) = ((n + 1) ! : ℚ) * coeff (n + 1) B := by
  sorry

end OMA.S_oeis_a379460
