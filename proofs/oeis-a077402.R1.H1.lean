import OMAReductions.R_oeis_a077402_R1
import Mathlib

/-!
A finite check: none of the first 51 terms of the base 3 Reverse-and-Add trajectory of 103 is a
base 3 palindrome. Carried out by kernel evaluation.
-/

open OMA.S_oeis_a077402 in
theorem A077402Small : ∀ k : ℕ, k ≤ 50 →
    ¬ ((Nat.digits 3 (Nat.iterate revAdd3 k 103)).reverse =
      Nat.digits 3 (Nat.iterate revAdd3 k 103)) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a077402_R1.H1 :=
  fun k hk => A077402Small k hk
