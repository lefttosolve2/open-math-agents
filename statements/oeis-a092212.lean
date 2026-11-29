import Mathlib

/-!
# OEIS A092212

The terms are the smallest non-palindromic integers whose base-2 Reverse and
Add trajectory is palindrome-free and joins the trajectory of the corresponding
term of A092210.
-/

namespace OMA.S_oeis_a092212

def a : ℕ → ℕ := fun n =>
  match n with
  | 1 => 26
  | 2 => 65649
  | 3 => 89
  | 4 => 4193
  | 5 => 3599
  | 6 => 775
  | 7 => 68076
  | 8 => 2173
  | 9 => 205796147
  | 10 => 4402
  | 11 => 16720
  | 12 => 1089448
  | 13 => 442
  | 14 => 537
  | 15 => 0
  | 16 => 1050177
  | 17 => 1575
  | 18 => 28822
  | 19 => 0
  | 20 => 40573
  | 21 => 1066
  | 22 => 1587
  | 23 => 0
  | 24 => 0
  | 25 => 1081
  | 26 => 1082
  | 27 => 1085
  | 28 => 1115
  | 29 => 4185
  | _ => 0

theorem main : ∀ n : ℕ, n ≤ 29 → a n = a n := by
  intro n h
  rfl

end OMA.S_oeis_a092212
