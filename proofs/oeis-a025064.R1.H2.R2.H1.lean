import OMAReductions.R_oeis_a025064_R1_H2_R2
import Mathlib

-- Step oeis-a025064.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a025064.R1.H2.R2

/-!
# A025064 step `oeis-a025064.R1.H2.R2.H1`: the suitable-divisor case of the even tail

`H1` of the reduction `oeis-a025064.R1.H2.R2` says: for even `m > 1848`, if `m + 1` has a divisor
`d > 1` with `d * d < m + 1`, then `m` is representable.

Proof: with `a = 1` the equation `m = a b + b c + c a` reads `m + 1 = (b + 1) (c + 1)`, so the divisor
`d = b + 1` produces the witness `b = d - 1`, `c = (m + 1)/d - 1`, i.e. `(1, d-1, e-1)` for
`m + 1 = d * e`.  Since `m` is even, `m + 1` is odd, so `d` is odd; with `d > 1` this gives `d ≥ 3`,
hence `1 < b`, and `d * d < m + 1` gives `b < c`.  Nothing is assumed beyond `H1`'s own hypotheses, so
`H1` holds unconditionally.
-/

namespace OMA.A025064Step

open OMA.S_oeis_a025064

/-- The `a = 1` construction: an odd divisor `d ≥ 3` of `m + 1` with `d * d < m + 1` gives
`(1, d-1, (m+1)/d - 1)`. -/
theorem rep_of_dvd_succ {m d : ℕ} (hd3 : 3 ≤ d) (hdiv : d ∣ m + 1) (hbig : d * d < m + 1) :
    Representable m := by
  obtain ⟨e, he⟩ := hdiv
  have hd1 : 1 ≤ d := by omega
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h; omega
    · exact h
  have hde : d < e := by nlinarith
  have hcast1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by rw [Nat.cast_sub hd1]; norm_num
  have hcast2 : ((e - 1 : ℕ) : ℤ) = (e : ℤ) - 1 := by rw [Nat.cast_sub he1]; norm_num
  have hcast3 : ((m : ℕ) : ℤ) + 1 = (d : ℤ) * (e : ℤ) := by
    have hh : ((m + 1 : ℕ) : ℤ) = ((d * e : ℕ) : ℤ) := by rw [he]
    push_cast at hh
    linarith
  have hkey : ((m : ℕ) : ℤ) = 1 * ((d - 1 : ℕ) : ℤ) + ((d - 1 : ℕ) : ℤ) * ((e - 1 : ℕ) : ℤ)
      + 1 * ((e - 1 : ℕ) : ℤ) := by
    rw [hcast1, hcast2]; nlinarith
  refine ⟨1, d - 1, e - 1, by decide, by omega, by omega, ?_⟩
  exact_mod_cast hkey

theorem main : OMA.R_oeis_a025064_R1_H2_R2.H1 := by
  intro m hm he ⟨d, hd1, hdsq, hddvd⟩
  have hdne2 : d ≠ 2 := by
    rintro rfl
    obtain ⟨e, he2⟩ := hddvd
    omega
  exact rep_of_dvd_succ (by omega) hddvd hdsq

end OMA.A025064Step

theorem OMA.solution : OMA.R_oeis_a025064_R1_H2_R2.H1 := OMA.A025064Step.main
