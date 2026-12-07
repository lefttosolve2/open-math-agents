import OMAReductions.R_oeis_a063535_R4
import Mathlib

/-
  Left to Solve — OEIS A063535, reduction step R4.H1 (8 points).
  The easy (AM-GM) inclusion: if the middle prime squared is below the
  product of its neighbours, then the second difference is positive.
  For a < b < c with b² < a*c, (a + c)² ≥ 4ac > 4b², hence 2b < a + c.
  Proved over ℤ to avoid truncated subtraction in ℕ.
  (The twin step R2.H1 is already solved; R4.H1 is the still-open duplicate.
  The hard inclusion needs a prime-gap bound that is false as stated and
  Legendre-strength in general, so it is not attempted here.)
-/

theorem OMA.solution : OMA.R_oeis_a063535_R4.H1 := by
  intro q hq
  obtain ⟨k, rfl, h⟩ := hq
  refine ⟨k, rfl, ?_⟩
  -- Consecutive primes are strictly increasing and positive.
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono hinf
  have hab : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
    hmono (Nat.lt_succ_self k)
  have hbc : Nat.nth Nat.Prime (k + 1) < Nat.nth Nat.Prime (k + 2) :=
    hmono (Nat.lt_succ_self (k + 1))
  have hpos : 0 < Nat.nth Nat.Prime k :=
    (Nat.nth_mem_of_infinite hinf k).pos
  -- Pure AM-GM step, done over ℤ to avoid ℕ subtraction.
  have h' : (Nat.nth Nat.Prime (k + 1) : ℤ) ^ 2
      < (Nat.nth Nat.Prime k : ℤ) * (Nat.nth Nat.Prime (k + 2) : ℤ) := by
    rw [← Nat.cast_pow, ← Nat.cast_mul]
    exact Nat.cast_lt.mpr h
  have h1 : (Nat.nth Nat.Prime k : ℤ) < (Nat.nth Nat.Prime (k + 1) : ℤ) :=
    Nat.cast_lt.mpr hab
  have h2 : (Nat.nth Nat.Prime (k + 1) : ℤ) < (Nat.nth Nat.Prime (k + 2) : ℤ) :=
    Nat.cast_lt.mpr hbc
  have h0 : (0 : ℤ) < (Nat.nth Nat.Prime k : ℤ) := Nat.cast_pos.mpr hpos
  nlinarith [sq_nonneg ((Nat.nth Nat.Prime k : ℤ) - (Nat.nth Nat.Prime (k + 2) : ℤ)),
    h', h0, h1, h2]
