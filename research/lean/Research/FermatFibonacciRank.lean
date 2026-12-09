import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Modular fast doubling excludes three candidate primes from prime Fibonacci ranks
dividing one third of their successor. The digits are listed least significant first. -/

namespace FermatFibonacciRank

private def index : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * index bs + if b then 1 else 0

private def pair (p : ℕ) : List Bool → ZMod p × ZMod p
  | [] => (0, 1)
  | b :: bs =>
    let (x, y) := pair p bs
    if b then (y ^ 2 + x ^ 2, y * (2 * x + y))
    else (x * (2 * y - x), y ^ 2 + x ^ 2)

private theorem pair_correct (p : ℕ) (bs : List Bool) :
    pair p bs = (↑(index bs).fib, ↑(index bs + 1).fib) := by
  induction bs with
  | nil => simp [index, pair]
  | cons b bs ih =>
    have h : (index bs).fib ≤ 2 * (index bs + 1).fib := by
      have := Nat.fib_le_fib_succ (n := index bs)
      omega
    cases b <;>
      simp [index, pair, ih, Nat.fib_two_mul, Nat.fib_two_mul_add_one,
        Nat.fib_two_mul_add_two, Nat.cast_sub h]

private theorem exclude (p : ℕ) (bs : List Bool) (n : ℕ) (hn : index bs = n)
    (hnz : (pair p bs).1 ≠ 0) : ¬p ∣ n.fib := by
  intro hd
  apply hnz
  rw [pair_correct, hn]
  exact (ZMod.natCast_eq_zero_iff _ _).2 hd

private def digits0 : List Bool :=
  [false, true, true, false, true, false, true, false, true, true,
   true, false, true, false, false, false, true, true, false, true,
   true, true, true, true, false, false, false, true, false, true,
   true, false, true, false, false, true, false, true, false, true,
   true, true, false, false, false, true, false, true, false, true,
   true, false, false, false, true]

private def digits1 : List Bool :=
  [false, true, true, false, true, false, true, false, true, false,
   true, true, false, false, true, false, false, true, false, true,
   true, true, false, false, true, true, true, false, true, false,
   true, false, true, false, false, true, true, false, false, true,
   true, true, true, false, true, true, true, false, true]

private def digits2 : List Bool :=
  [false, true, true, false, true, false, true, false, true, false,
   true, false, false, true, true, true, true, true, true, false,
   false, true, true, true]

set_option maxRecDepth 10000 in
theorem no_division_at_third {l : ℕ}
    (hl : l = 59649589127497217 ∨ l = 1238926361552897 ∨ l = 45592577) :
    ¬l ∣ ((l + 1) / 3).fib := by
  rcases hl with rfl | rfl | rfl
  · exact exclude _ digits0 _ (by decide +kernel) (by decide +kernel)
  · exact exclude _ digits1 _ (by decide +kernel) (by decide +kernel)
  · exact exclude _ digits2 _ (by decide +kernel) (by decide +kernel)

end FermatFibonacciRank
