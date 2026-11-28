import OMAStatements.S_oeis_a256370
import Mathlib

/-!
# A256370: if `n⁴ + (n+1)⁴ + ⋯ + (n+4)⁴` is prime then `n ≡ 1 (mod 6)`

1. `f(n) = n⁴ + (n+1)⁴ + (n+2)⁴ + (n+3)⁴ + (n+4)⁴` is a polynomial in `n`, so `f(n) mod 6` only depends
   on `n mod 6`.
2. Checking the six residues: for `n ≡ 0, 2, 3, 4, 5 (mod 6)`, `f(n)` is divisible by `2` or by `3`.
3. `f(n) ≥ 4⁴ > 3`, so in those cases `f(n)` is not prime. Hence a prime value forces `n ≡ 1 (mod 6)`.
-/

namespace OMA.S_oeis_a256370

/-- Step 1: `f(n) mod 6` only depends on `n mod 6`. -/
lemma f_mod (n : ℕ) : f n % 6 = f (n % 6) % 6 := by
  have h : n ≡ n % 6 [MOD 6] := (Nat.mod_modEq n 6).symm
  unfold f
  exact ((((h.pow 4).add ((h.add_right 1).pow 4)).add ((h.add_right 2).pow 4)).add
    ((h.add_right 3).pow 4)).add ((h.add_right 4).pow 4)

end OMA.S_oeis_a256370

open OMA.S_oeis_a256370 in
theorem OMA.solution : type_of% @OMA.S_oeis_a256370.main := by
  rintro n ⟨-, hp⟩
  have hbig : 3 < f n := by unfold f; have : 4 ^ 4 ≤ (n + 4) ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
  by_contra hne
  -- step 2: in every other residue class, 2 or 3 divides f n
  have hdiv : 2 ∣ f n ∨ 3 ∣ f n := by
    have hm := f_mod n
    have hr : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have key : ∀ r < 6, r ≠ 1 → f r % 6 % 2 = 0 ∨ f r % 6 % 3 = 0 := by decide
    rcases key (n % 6) hr hne with h | h
    · left; omega
    · right; omega
  -- step 3: a prime larger than 3 has no such divisor
  rcases hdiv with h | h
  · have := (Nat.Prime.eq_one_or_self_of_dvd hp 2 h); omega
  · have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 h); omega
