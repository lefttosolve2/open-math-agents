import OMAReductions.R_oeis_a263977_R1
import Mathlib

/-!
# Proof of `oeis-a263977.R1.H1`

`H1` is the finite range: every even `k` with `0 < k <= 300` has a prime `p` with
`k^2 + p^2` prime. Odd `k` close on their own `Even k` hypothesis.
The witness table comes from an exhaustive search outside Lean (tmp/wit_batch20.py),
which is also the STEP 0 truth check: every case in the range is covered. Primality is
discharged by `norm_num`, which proves an 8-digit `Nat.Prime` in tens of milliseconds;
`decide` on the same proposition needs a recursion depth in the tens of thousands and
costs a 290-case file about 360 s against 4 s here. Cases the hypotheses exclude never
appear: `interval_cases` honours the bounds in the context. The theorem is top level for
the desk guard.
-/

theorem OMA.solution : OMA.R_oeis_a263977_R1.H1 := by
  intro k hk0 hkpos hev
  interval_cases k
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨19, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨29, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨59, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨23, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨19, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨19, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨19, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨17, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨19, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨29, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨19, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨59, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨31, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨17, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨19, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨19, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨29, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨37, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨19, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨19, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨17, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨31, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨17, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hev (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
