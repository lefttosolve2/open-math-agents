import OMAReductions.R_oeis_a323250_R2

-- Step oeis-a323250.R2.H2: no odd non-square satisfies the A323250 congruence.
-- Credit: @mellon6767

/-!
Step `oeis-a323250.R2.H2` of reduction `oeis-a323250.R2`.

`H2` says: if `k > 1` is odd, is not a perfect square, and satisfies
`k^3 ≡ d(k) [MOD sigma(k)]`, then `False`.

This is exactly the contrapositive of `A323250.odd_solution_is_square`, proved in the
reduction module itself: an odd solution must be a perfect square (the divisor sum of a
non-square is even, so the congruence forces `k^3` and `d(k)` to have the same parity, but
`k^3` is odd and `d(k)` is even).
-/

namespace OMA.A323250R2H2

theorem main : OMA.R_oeis_a323250_R2.H2 := by
  intro k hk hodd hnsq hcong
  exact hnsq (A323250.odd_solution_is_square hk hodd hcong)

end OMA.A323250R2H2

theorem OMA.solution : OMA.R_oeis_a323250_R2.H2 := OMA.A323250R2H2.main