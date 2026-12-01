import OMAReductions.R_oeis_a282318_R1

-- Step oeis-a282318.R1.H1: the finite range n <= 300 split off by reduction oeis-a282318.R1
-- Credit: @dogaozden (the reduction author)
-- A282318 asks that every n > 10 is a prime plus a squarefree non-prime. A search outside Lean finds the
-- split for all 290 cases with the prime at most 29, so the prime test is a handful of divisions and the
-- non-prime test is one division by its smallest prime factor.
-- Squarefree is not decidable for the kernel here: its instance is decidable_of_iff off Nat.minSqFac, whose
-- well-founded loop the kernel will not unfold, and Mathlib's norm_num extension for it is commented out on
-- this pin. Below 301 a square factor is at least 4, so squarefreeness is checked against the squares
-- 4, 9, ..., 289, which the kernel can evaluate. The finite range goes case by case: one Finset decide over
-- the whole range does not finish, 290 small ones do.

namespace LStep_oeis_a282318_R1_H1

/-- Below 301, squarefree means divisible by none of 4, 9, 16, ..., 289. -/
theorem sqf {m : ℕ} (hm : m <= 300) (h : ∀ k ∈ Finset.Icc 2 17, ¬k * k ∣ m) :
    Squarefree m := by
  intro x hxd
  have hm0 : m ≠ 0 := fun he => h 2 (by decide) (by rw [he]; exact Nat.dvd_zero 4)
  have hx0 : x ≠ 0 := fun he => hm0 (by rw [he, zero_mul, zero_dvd_iff] at hxd; exact hxd)
  have hxx : x * x <= m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hxd
  by_cases hx1 : x = 1
  . rw [hx1]
    exact isUnit_one
  . have hx2 : 2 <= x := by omega
    have hle : x <= Nat.sqrt 300 := Nat.le_sqrt.2 (Nat.le_trans hxx hm)
    exact absurd hxd (h x (Finset.mem_Icc.mpr ⟨hx2, Nat.le_trans hle (by norm_num : Nat.sqrt 300 <= 17)⟩))

/-- A number with a divisor strictly between 1 and itself is not prime. -/
theorem notPrime {m : ℕ} (q : ℕ) (hq2 : 2 <= q) (hqm : q < m) (hq : q ∣ m) : ¬ m.Prime := by
  intro hp
  have h := hp.eq_one_or_self_of_dvd q hq
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem leaf : OMA.R_oeis_a282318_R1.H1 := by
  intro n hn hn0
  interval_cases n
  . exact ⟨5, 6, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 10, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 10, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨13, 1, by decide, squarefree_one, Nat.not_prime_one, by decide⟩
  . exact ⟨5, 10, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 14, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 14, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 15, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 14, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 15, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨7, 14, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨7, 15, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨13, 10, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 22, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 22, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 21, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 22, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 26, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 26, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨29, 1, by decide, squarefree_one, Nat.not_prime_one, by decide⟩
  . exact ⟨5, 26, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 30, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 30, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨13, 21, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 30, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 34, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 34, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 35, by decide, sqf (by decide) (by decide), notPrime 5 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 34, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 38, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 38, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 39, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 38, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 42, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 42, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨7, 39, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 42, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 46, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 46, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨11, 39, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 46, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨13, 39, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨7, 46, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 51, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨13, 42, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 51, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨11, 46, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 55, by decide, sqf (by decide) (by decide), notPrime 5 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨13, 46, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 58, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 58, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 57, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 58, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 62, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 62, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨11, 55, by decide, sqf (by decide) (by decide), notPrime 5 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 62, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 66, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 66, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 65, by decide, sqf (by decide) (by decide), notPrime 5 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 66, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 70, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 70, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 69, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 70, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 74, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 74, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨13, 65, by decide, sqf (by decide) (by decide), notPrime 5 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 74, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 78, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 78, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 77, by decide, sqf (by decide) (by decide), notPrime 7 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 78, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 82, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 82, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨17, 69, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 82, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 86, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 86, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 87, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 86, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 87, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨7, 86, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 91, by decide, sqf (by decide) (by decide), notPrime 7 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨13, 82, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 94, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 94, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 95, by decide, sqf (by decide) (by decide), notPrime 5 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 94, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 95, by decide, sqf (by decide) (by decide), notPrime 5 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨7, 94, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨7, 95, by decide, sqf (by decide) (by decide), notPrime 5 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨17, 86, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 102, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 102, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨11, 95, by decide, sqf (by decide) (by decide), notPrime 5 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 102, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 106, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 106, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 105, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 106, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 110, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 110, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 111, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 110, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 114, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 114, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 115, by decide, sqf (by decide) (by decide), notPrime 5 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 114, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 118, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 118, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 119, by decide, sqf (by decide) (by decide), notPrime 7 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 118, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 122, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 122, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 123, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 122, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 123, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨7, 122, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨7, 123, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨13, 118, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 130, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 130, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 129, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 130, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 134, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 134, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 133, by decide, sqf (by decide) (by decide), notPrime 7 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 134, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 138, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 138, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨13, 129, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 138, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 142, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 142, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 143, by decide, sqf (by decide) (by decide), notPrime 11 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 142, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 146, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 146, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 145, by decide, sqf (by decide) (by decide), notPrime 5 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 146, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨7, 145, by decide, sqf (by decide) (by decide), notPrime 5 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨7, 146, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨11, 143, by decide, sqf (by decide) (by decide), notPrime 11 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨13, 142, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 154, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 154, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 155, by decide, sqf (by decide) (by decide), notPrime 5 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 154, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 158, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 158, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 159, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 158, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 161, by decide, sqf (by decide) (by decide), notPrime 7 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨7, 158, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 161, by decide, sqf (by decide) (by decide), notPrime 7 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨13, 154, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 166, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 166, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 165, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 166, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 170, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 170, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨13, 161, by decide, sqf (by decide) (by decide), notPrime 7 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 170, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 174, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 174, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨13, 165, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 174, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 178, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 178, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 177, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 178, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 182, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 182, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 183, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 182, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 186, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 186, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 187, by decide, sqf (by decide) (by decide), notPrime 11 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 186, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 190, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 190, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨7, 187, by decide, sqf (by decide) (by decide), notPrime 11 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 190, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 194, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 194, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 195, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 194, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 195, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨7, 194, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨7, 195, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨13, 190, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 202, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 202, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 203, by decide, sqf (by decide) (by decide), notPrime 7 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 202, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 206, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 206, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 205, by decide, sqf (by decide) (by decide), notPrime 5 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 206, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 210, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 210, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 209, by decide, sqf (by decide) (by decide), notPrime 11 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 210, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 214, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 214, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 215, by decide, sqf (by decide) (by decide), notPrime 5 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 214, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 218, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 218, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 219, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 218, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 222, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 222, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 221, by decide, sqf (by decide) (by decide), notPrime 13 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 222, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 226, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 226, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨11, 219, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 226, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 230, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 230, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 231, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 230, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 231, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨7, 230, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 235, by decide, sqf (by decide) (by decide), notPrime 5 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨13, 226, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 238, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 238, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 237, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 238, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨7, 237, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨7, 238, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨11, 235, by decide, sqf (by decide) (by decide), notPrime 5 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨17, 230, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 246, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 246, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 247, by decide, sqf (by decide) (by decide), notPrime 13 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 246, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 249, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨7, 246, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 249, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨17, 238, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 254, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 254, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 255, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 254, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 258, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 258, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 259, by decide, sqf (by decide) (by decide), notPrime 7 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 258, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 262, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 262, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨7, 259, by decide, sqf (by decide) (by decide), notPrime 7 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 262, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 266, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 266, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 267, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 266, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 267, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨7, 266, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨7, 267, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨13, 262, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 274, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 274, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 273, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 274, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 278, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 278, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨17, 265, by decide, sqf (by decide) (by decide), notPrime 5 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 278, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 282, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 282, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨13, 273, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 282, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 286, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 286, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 287, by decide, sqf (by decide) (by decide), notPrime 7 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 286, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 290, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 290, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 291, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 290, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨5, 291, by decide, sqf (by decide) (by decide), notPrime 3 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨7, 290, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨3, 295, by decide, sqf (by decide) (by decide), notPrime 5 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨13, 286, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩
  . exact ⟨2, 298, by decide, sqf (by decide) (by decide), notPrime 2 (by decide) (by decide) (by decide), by decide⟩

end LStep_oeis_a282318_R1_H1

theorem OMA.solution : OMA.R_oeis_a282318_R1.H1 := LStep_oeis_a282318_R1_H1.leaf
