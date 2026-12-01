import OMAReductions.R_oeis_a304720_R1

-- Step oeis-a304720.R1.H1: the finite range 2 <= n <= 300 split off by reduction oeis-a304720.R1
-- Credit: @keiichisince1986-bot (A304720) and the author of the reduction
-- A304720 asks that for every n > 1 some n - (4^k - k) is positive and squarefree. The costs 4^k - k
-- for k <= 3 are 1, 3, 14 and 61, and a search outside Lean finds a squarefree witness in that set for
-- every one of the 299 cases of the finite range (183 at k = 0, 85 at k = 1, 30 at k = 2, 1 at k = 3).
-- Squarefree is not decidable for the kernel here: its instance runs Nat.minSqFac, whose well-founded
-- loop the kernel will not unfold, and Mathlib's norm_num extension for it is commented out on this pin.
-- Below 301 a square factor is at least 4, so squarefreeness is checked against the squares
-- 4, 9, ..., 289, which the kernel can evaluate, and the finite range goes case by case.

namespace LStep_oeis_a304720_R1_H1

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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem leaf : OMA.R_oeis_a304720_R1.H1 := by
  intro n hn hn0
  interval_cases n
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨3, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨2, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨1, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩
  . exact ⟨0, by decide, sqf (by decide) (by decide)⟩

end LStep_oeis_a304720_R1_H1

theorem OMA.solution : OMA.R_oeis_a304720_R1.H1 := LStep_oeis_a304720_R1_H1.leaf
