import OMAReductions.R_oeis_a166945_R1
import Mathlib

/-!
A finite check over 2 ≤ n ≤ 200: whenever the first difference at n is a record exceeding 5, it
is the larger of a pair of twin primes. Carried out by kernel evaluation after putting the
record condition in bounded form.
-/

open OMA.S_oeis_a166945 in
theorem A166945Small : ∀ n : ℕ, n ≤ 200 → 2 ≤ n →
    (∀ k : ℕ, k < n → 2 ≤ k → diff k < diff n) → 5 < diff n →
    Nat.Prime (diff n) ∧ Nat.Prime (diff n - 2) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a166945_R1.H1 :=
  fun n hn h2 hrec h5 => A166945Small n hn h2 (fun k hk hk2 => hrec k hk2 hk) h5
