import OMAReductions.R_oeis_a248125_R1
import Mathlib

/-!
# oeis-a248125.R1.H1: witnesses for the small and exceptional `n`

For `0 < n ≤ 66` and `n = 364, 408` the least witness `m = a(n)` is taken from the b-file of
A248125 (the largest is `a(408) = 420`). `C(2k, k)` is rewritten as `(2k)! / (k! k!)` and each
divisibility is checked by `decide` in the kernel.
-/

namespace A248125H1

theorem cb (k : ℕ) : Nat.choose (2 * k) k = (2 * k).factorial / (k.factorial * k.factorial) := by
  rw [Nat.choose_eq_factorial_div_factorial (by omega), show 2 * k - k = k by omega]

theorem ok (m n : ℕ) (hm : 0 < m)
    (h : ((2 * m).factorial / (m.factorial * m.factorial) +
      (2 * n).factorial / (n.factorial * n.factorial)) % (m + n) = 0) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ Nat.choose (2 * m) m + Nat.choose (2 * n) n :=
  ⟨m, hm, by rw [cb, cb]; exact Nat.dvd_of_mod_eq_zero h⟩

end A248125H1

open A248125H1 in
theorem OMA.solution : OMA.R_oeis_a248125_R1.H1 := by
  intro n hn hs
  rcases hs with hs | rfl | rfl
  · interval_cases n
    · exact ok 1 _ (by norm_num) (by decide +kernel)
    · exact ok 2 _ (by norm_num) (by decide +kernel)
    · exact ok 5 _ (by norm_num) (by decide +kernel)
    · exact ok 16 _ (by norm_num) (by decide +kernel)
    · exact ok 3 _ (by norm_num) (by decide +kernel)
    · exact ok 6 _ (by norm_num) (by decide +kernel)
    · exact ok 2 _ (by norm_num) (by decide +kernel)
    · exact ok 22 _ (by norm_num) (by decide +kernel)
    · exact ok 101 _ (by norm_num) (by decide +kernel)
    · exact ok 6 _ (by norm_num) (by decide +kernel)
    · exact ok 21 _ (by norm_num) (by decide +kernel)
    · exact ok 86 _ (by norm_num) (by decide +kernel)
    · exact ok 43 _ (by norm_num) (by decide +kernel)
    · exact ok 16 _ (by norm_num) (by decide +kernel)
    · exact ok 15 _ (by norm_num) (by decide +kernel)
    · exact ok 4 _ (by norm_num) (by decide +kernel)
    · exact ok 3 _ (by norm_num) (by decide +kernel)
    · exact ok 6 _ (by norm_num) (by decide +kernel)
    · exact ok 21 _ (by norm_num) (by decide +kernel)
    · exact ok 20 _ (by norm_num) (by decide +kernel)
    · exact ok 11 _ (by norm_num) (by decide +kernel)
    · exact ok 8 _ (by norm_num) (by decide +kernel)
    · exact ok 49 _ (by norm_num) (by decide +kernel)
    · exact ok 48 _ (by norm_num) (by decide +kernel)
    · exact ok 7 _ (by norm_num) (by decide +kernel)
    · exact ok 22 _ (by norm_num) (by decide +kernel)
    · exact ok 29 _ (by norm_num) (by decide +kernel)
    · exact ok 28 _ (by norm_num) (by decide +kernel)
    · exact ok 27 _ (by norm_num) (by decide +kernel)
    · exact ok 26 _ (by norm_num) (by decide +kernel)
    · exact ok 25 _ (by norm_num) (by decide +kernel)
    · exact ok 49 _ (by norm_num) (by decide +kernel)
    · exact ok 11 _ (by norm_num) (by decide +kernel)
    · exact ok 29 _ (by norm_num) (by decide +kernel)
    · exact ok 133 _ (by norm_num) (by decide +kernel)
    · exact ok 20 _ (by norm_num) (by decide +kernel)
    · exact ok 19 _ (by norm_num) (by decide +kernel)
    · exact ok 22 _ (by norm_num) (by decide +kernel)
    · exact ok 71 _ (by norm_num) (by decide +kernel)
    · exact ok 70 _ (by norm_num) (by decide +kernel)
    · exact ok 7 _ (by norm_num) (by decide +kernel)
    · exact ok 18 _ (by norm_num) (by decide +kernel)
    · exact ok 13 _ (by norm_num) (by decide +kernel)
    · exact ok 46 _ (by norm_num) (by decide +kernel)
    · exact ok 11 _ (by norm_num) (by decide +kernel)
    · exact ok 14 _ (by norm_num) (by decide +kernel)
    · exact ok 25 _ (by norm_num) (by decide +kernel)
    · exact ok 24 _ (by norm_num) (by decide +kernel)
    · exact ok 23 _ (by norm_num) (by decide +kernel)
    · exact ok 93 _ (by norm_num) (by decide +kernel)
    · exact ok 45 _ (by norm_num) (by decide +kernel)
    · exact ok 80 _ (by norm_num) (by decide +kernel)
    · exact ok 43 _ (by norm_num) (by decide +kernel)
    · exact ok 67 _ (by norm_num) (by decide +kernel)
    · exact ok 29 _ (by norm_num) (by decide +kernel)
    · exact ok 286 _ (by norm_num) (by decide +kernel)
    · exact ok 171 _ (by norm_num) (by decide +kernel)
    · exact ok 102 _ (by norm_num) (by decide +kernel)
    · exact ok 97 _ (by norm_num) (by decide +kernel)
    · exact ok 38 _ (by norm_num) (by decide +kernel)
    · exact ok 71 _ (by norm_num) (by decide +kernel)
    · exact ok 70 _ (by norm_num) (by decide +kernel)
    · exact ok 69 _ (by norm_num) (by decide +kernel)
    · exact ok 101 _ (by norm_num) (by decide +kernel)
    · exact ok 67 _ (by norm_num) (by decide +kernel)
    · exact ok 66 _ (by norm_num) (by decide +kernel)
  · exact ok 372 _ (by norm_num) (by decide +kernel)
  · exact ok 420 _ (by norm_num) (by decide +kernel)
