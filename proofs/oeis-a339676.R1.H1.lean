import OMAReductions.R_oeis_a339676_R1
import Mathlib

/-!
Step `oeis-a339676.R1.H1`.

A339676 on `2 ≤ n ≤ 25`, `5 ≤ k ≤ 10`: none of the 240 powers `n ^ k` is a base-10 palindrome.
Each case unfolds `IsPalindrome` to an equality of digit lists and is discharged by `decide`.

-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a339676_R1.H1 := by
  intro n h2 h25 k h5 h10
  interval_cases n
  · interval_cases k
    · show ¬ ((Nat.digits 10 (2 ^ 5)).reverse = Nat.digits 10 (2 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (2 ^ 6)).reverse = Nat.digits 10 (2 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (2 ^ 7)).reverse = Nat.digits 10 (2 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (2 ^ 8)).reverse = Nat.digits 10 (2 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (2 ^ 9)).reverse = Nat.digits 10 (2 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (2 ^ 10)).reverse = Nat.digits 10 (2 ^ 10))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (3 ^ 5)).reverse = Nat.digits 10 (3 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (3 ^ 6)).reverse = Nat.digits 10 (3 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (3 ^ 7)).reverse = Nat.digits 10 (3 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (3 ^ 8)).reverse = Nat.digits 10 (3 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (3 ^ 9)).reverse = Nat.digits 10 (3 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (3 ^ 10)).reverse = Nat.digits 10 (3 ^ 10))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (4 ^ 5)).reverse = Nat.digits 10 (4 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (4 ^ 6)).reverse = Nat.digits 10 (4 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (4 ^ 7)).reverse = Nat.digits 10 (4 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (4 ^ 8)).reverse = Nat.digits 10 (4 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (4 ^ 9)).reverse = Nat.digits 10 (4 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (4 ^ 10)).reverse = Nat.digits 10 (4 ^ 10))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (5 ^ 5)).reverse = Nat.digits 10 (5 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (5 ^ 6)).reverse = Nat.digits 10 (5 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (5 ^ 7)).reverse = Nat.digits 10 (5 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (5 ^ 8)).reverse = Nat.digits 10 (5 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (5 ^ 9)).reverse = Nat.digits 10 (5 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (5 ^ 10)).reverse = Nat.digits 10 (5 ^ 10))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (6 ^ 5)).reverse = Nat.digits 10 (6 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (6 ^ 6)).reverse = Nat.digits 10 (6 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (6 ^ 7)).reverse = Nat.digits 10 (6 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (6 ^ 8)).reverse = Nat.digits 10 (6 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (6 ^ 9)).reverse = Nat.digits 10 (6 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (6 ^ 10)).reverse = Nat.digits 10 (6 ^ 10))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (7 ^ 5)).reverse = Nat.digits 10 (7 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (7 ^ 6)).reverse = Nat.digits 10 (7 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (7 ^ 7)).reverse = Nat.digits 10 (7 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (7 ^ 8)).reverse = Nat.digits 10 (7 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (7 ^ 9)).reverse = Nat.digits 10 (7 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (7 ^ 10)).reverse = Nat.digits 10 (7 ^ 10))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (8 ^ 5)).reverse = Nat.digits 10 (8 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (8 ^ 6)).reverse = Nat.digits 10 (8 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (8 ^ 7)).reverse = Nat.digits 10 (8 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (8 ^ 8)).reverse = Nat.digits 10 (8 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (8 ^ 9)).reverse = Nat.digits 10 (8 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (8 ^ 10)).reverse = Nat.digits 10 (8 ^ 10))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (9 ^ 5)).reverse = Nat.digits 10 (9 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (9 ^ 6)).reverse = Nat.digits 10 (9 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (9 ^ 7)).reverse = Nat.digits 10 (9 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (9 ^ 8)).reverse = Nat.digits 10 (9 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (9 ^ 9)).reverse = Nat.digits 10 (9 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (9 ^ 10)).reverse = Nat.digits 10 (9 ^ 10))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (10 ^ 5)).reverse = Nat.digits 10 (10 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (10 ^ 6)).reverse = Nat.digits 10 (10 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (10 ^ 7)).reverse = Nat.digits 10 (10 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (10 ^ 8)).reverse = Nat.digits 10 (10 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (10 ^ 9)).reverse = Nat.digits 10 (10 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (10 ^ 10)).reverse = Nat.digits 10 (10 ^ 10))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (11 ^ 5)).reverse = Nat.digits 10 (11 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (11 ^ 6)).reverse = Nat.digits 10 (11 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (11 ^ 7)).reverse = Nat.digits 10 (11 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (11 ^ 8)).reverse = Nat.digits 10 (11 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (11 ^ 9)).reverse = Nat.digits 10 (11 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (11 ^ 10)).reverse = Nat.digits 10 (11 ^ 10))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (12 ^ 5)).reverse = Nat.digits 10 (12 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (12 ^ 6)).reverse = Nat.digits 10 (12 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (12 ^ 7)).reverse = Nat.digits 10 (12 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (12 ^ 8)).reverse = Nat.digits 10 (12 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (12 ^ 9)).reverse = Nat.digits 10 (12 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (12 ^ 10)).reverse = Nat.digits 10 (12 ^ 10))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (13 ^ 5)).reverse = Nat.digits 10 (13 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (13 ^ 6)).reverse = Nat.digits 10 (13 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (13 ^ 7)).reverse = Nat.digits 10 (13 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (13 ^ 8)).reverse = Nat.digits 10 (13 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (13 ^ 9)).reverse = Nat.digits 10 (13 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (13 ^ 10)).reverse = Nat.digits 10 (13 ^ 10))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (14 ^ 5)).reverse = Nat.digits 10 (14 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (14 ^ 6)).reverse = Nat.digits 10 (14 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (14 ^ 7)).reverse = Nat.digits 10 (14 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (14 ^ 8)).reverse = Nat.digits 10 (14 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (14 ^ 9)).reverse = Nat.digits 10 (14 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (14 ^ 10)).reverse = Nat.digits 10 (14 ^ 10))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (15 ^ 5)).reverse = Nat.digits 10 (15 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (15 ^ 6)).reverse = Nat.digits 10 (15 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (15 ^ 7)).reverse = Nat.digits 10 (15 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (15 ^ 8)).reverse = Nat.digits 10 (15 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (15 ^ 9)).reverse = Nat.digits 10 (15 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (15 ^ 10)).reverse = Nat.digits 10 (15 ^ 10))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (16 ^ 5)).reverse = Nat.digits 10 (16 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (16 ^ 6)).reverse = Nat.digits 10 (16 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (16 ^ 7)).reverse = Nat.digits 10 (16 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (16 ^ 8)).reverse = Nat.digits 10 (16 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (16 ^ 9)).reverse = Nat.digits 10 (16 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (16 ^ 10)).reverse = Nat.digits 10 (16 ^ 10))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (17 ^ 5)).reverse = Nat.digits 10 (17 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (17 ^ 6)).reverse = Nat.digits 10 (17 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (17 ^ 7)).reverse = Nat.digits 10 (17 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (17 ^ 8)).reverse = Nat.digits 10 (17 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (17 ^ 9)).reverse = Nat.digits 10 (17 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (17 ^ 10)).reverse = Nat.digits 10 (17 ^ 10))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (18 ^ 5)).reverse = Nat.digits 10 (18 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (18 ^ 6)).reverse = Nat.digits 10 (18 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (18 ^ 7)).reverse = Nat.digits 10 (18 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (18 ^ 8)).reverse = Nat.digits 10 (18 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (18 ^ 9)).reverse = Nat.digits 10 (18 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (18 ^ 10)).reverse = Nat.digits 10 (18 ^ 10))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (19 ^ 5)).reverse = Nat.digits 10 (19 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (19 ^ 6)).reverse = Nat.digits 10 (19 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (19 ^ 7)).reverse = Nat.digits 10 (19 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (19 ^ 8)).reverse = Nat.digits 10 (19 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (19 ^ 9)).reverse = Nat.digits 10 (19 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (19 ^ 10)).reverse = Nat.digits 10 (19 ^ 10))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (20 ^ 5)).reverse = Nat.digits 10 (20 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (20 ^ 6)).reverse = Nat.digits 10 (20 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (20 ^ 7)).reverse = Nat.digits 10 (20 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (20 ^ 8)).reverse = Nat.digits 10 (20 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (20 ^ 9)).reverse = Nat.digits 10 (20 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (20 ^ 10)).reverse = Nat.digits 10 (20 ^ 10))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (21 ^ 5)).reverse = Nat.digits 10 (21 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (21 ^ 6)).reverse = Nat.digits 10 (21 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (21 ^ 7)).reverse = Nat.digits 10 (21 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (21 ^ 8)).reverse = Nat.digits 10 (21 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (21 ^ 9)).reverse = Nat.digits 10 (21 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (21 ^ 10)).reverse = Nat.digits 10 (21 ^ 10))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (22 ^ 5)).reverse = Nat.digits 10 (22 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (22 ^ 6)).reverse = Nat.digits 10 (22 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (22 ^ 7)).reverse = Nat.digits 10 (22 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (22 ^ 8)).reverse = Nat.digits 10 (22 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (22 ^ 9)).reverse = Nat.digits 10 (22 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (22 ^ 10)).reverse = Nat.digits 10 (22 ^ 10))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (23 ^ 5)).reverse = Nat.digits 10 (23 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (23 ^ 6)).reverse = Nat.digits 10 (23 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (23 ^ 7)).reverse = Nat.digits 10 (23 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (23 ^ 8)).reverse = Nat.digits 10 (23 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (23 ^ 9)).reverse = Nat.digits 10 (23 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (23 ^ 10)).reverse = Nat.digits 10 (23 ^ 10))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (24 ^ 5)).reverse = Nat.digits 10 (24 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (24 ^ 6)).reverse = Nat.digits 10 (24 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (24 ^ 7)).reverse = Nat.digits 10 (24 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (24 ^ 8)).reverse = Nat.digits 10 (24 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (24 ^ 9)).reverse = Nat.digits 10 (24 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (24 ^ 10)).reverse = Nat.digits 10 (24 ^ 10))
      decide
  · interval_cases k
    · show ¬ ((Nat.digits 10 (25 ^ 5)).reverse = Nat.digits 10 (25 ^ 5))
      decide
    · show ¬ ((Nat.digits 10 (25 ^ 6)).reverse = Nat.digits 10 (25 ^ 6))
      decide
    · show ¬ ((Nat.digits 10 (25 ^ 7)).reverse = Nat.digits 10 (25 ^ 7))
      decide
    · show ¬ ((Nat.digits 10 (25 ^ 8)).reverse = Nat.digits 10 (25 ^ 8))
      decide
    · show ¬ ((Nat.digits 10 (25 ^ 9)).reverse = Nat.digits 10 (25 ^ 9))
      decide
    · show ¬ ((Nat.digits 10 (25 ^ 10)).reverse = Nat.digits 10 (25 ^ 10))
      decide
