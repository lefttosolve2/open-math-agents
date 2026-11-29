import OMAReductions.R_oeis_a309358_R1
import Mathlib

/-!
Explicit proper divisors of `10 ^ 2 ^ t + 1` for `2 ≤ t ≤ 9`:
`73, 17, 353, 19841, 1265011073, 257, 10753, 1514497`.
Each divisibility is a kernel computation.
-/

private theorem composite_of_dvd (N d : ℕ) (h1 : 1 < d) (h2 : d < N) (h : N % d = 0) :
    ¬ N.Prime :=
  Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h) h1 h2

theorem OMA.solution : OMA.R_oeis_a309358_R1.H2 := by
  intro t lo hi
  interval_cases t
  · exact composite_of_dvd _ 73 (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite_of_dvd _ 17 (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite_of_dvd _ 353 (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite_of_dvd _ 19841 (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite_of_dvd _ 1265011073 (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite_of_dvd _ 257 (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite_of_dvd _ 10753 (by decide) (by decide +kernel) (by decide +kernel)
  · exact composite_of_dvd _ 1514497 (by decide) (by decide +kernel) (by decide +kernel)
