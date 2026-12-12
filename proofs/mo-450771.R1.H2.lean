import OMAReductions.R_mo_450771_R1
import Mathlib.Tactic
-- Step mo-450771.R1.H2: hypothesis H2 of reduction mo-450771.R1
-- Credit: @ehsanmok
-- k(k+1) is even, so n! + 1 = k(k+1)/2 gives k(k+1) = 2(n! + 1) and (2k+1)^2 = 4k(k+1) + 1 = 8 n! + 9.
-- For n < 15, n /= 2, the number 8 n! + 9 lies strictly between r^2 and (r+1)^2 for an explicit r, so it is not
-- a square; n = 2 gives n! + 1 = 3.

namespace OMA.Amo450771H2

theorem key (n k : ℕ) (h : n.factorial + 1 = k * (k + 1) / 2) : 8 * n.factorial + 9 = (2 * k + 1) ^ 2 := by
  have hev : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
  have hx : k * (k + 1) = 2 * (n.factorial + 1) := by
    rw [h, Nat.mul_div_cancel' hev]
  have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  omega

theorem notSq (M r : ℕ) (h1 : r * r < M) (h2 : M < (r + 1) * (r + 1)) : ∀ x : ℕ, x ^ 2 ≠ M := by
  intro x hx
  rcases le_or_gt x r with hxr | hxr
  · have : x * x ≤ r * r := Nat.mul_le_mul hxr hxr
    nlinarith
  · have : (r + 1) * (r + 1) ≤ x * x := Nat.mul_le_mul hxr hxr
    nlinarith

end OMA.Amo450771H2

open OMA.Amo450771H2 in
theorem OMA.solution : OMA.R_mo_450771_R1.H2 := by
  refine ⟨fun n k hn h => ?_, fun n k h => key n k h⟩
  interval_cases n
  · exact absurd (key _ k h).symm (notSq _ 4 (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) _)
  · exact absurd (key _ k h).symm (notSq _ 4 (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) _)
  · norm_num [Nat.factorial]
  · exact absurd (key _ k h).symm (notSq _ 7 (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) _)
  · exact absurd (key _ k h).symm (notSq _ 14 (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) _)
  · exact absurd (key _ k h).symm (notSq _ 31 (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) _)
  · exact absurd (key _ k h).symm (notSq _ 75 (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) _)
  · exact absurd (key _ k h).symm (notSq _ 200 (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) _)
  · exact absurd (key _ k h).symm (notSq _ 567 (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) _)
  · exact absurd (key _ k h).symm (notSq _ 1703 (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) _)
  · exact absurd (key _ k h).symm (notSq _ 5387 (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) _)
  · exact absurd (key _ k h).symm (notSq _ 17869 (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) _)
  · exact absurd (key _ k h).symm (notSq _ 61903 (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) _)
  · exact absurd (key _ k h).symm (notSq _ 223195 (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) _)
  · exact absurd (key _ k h).symm (notSq _ 835120 (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) _)
