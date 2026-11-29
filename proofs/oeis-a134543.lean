import OMAStatements.S_oeis_a134543
import Mathlib

/-!
Proof of the conjecture on OEIS A134543: read from the right, the rows tend to the
triangular numbers.

If n > 2j and n - j ≤ i ≤ n, then i ≤ n < 2i, so floor(n/i) = 1 and A002321(1) = 1.
Hence T(n, n-j) = Sum_{t=0..j} (t+1) = (j+1)(j+2)/2 for all n > 2j: the sequence is
eventually constant, so it converges to that value.
-/

namespace OMA.A134543Proof

open OMA.S_oeis_a134543

theorem mertens_one : mertens 1 = 1 := by decide +kernel

theorem tri (k : ℕ) : ∀ m : ℕ,
    2 * ∑ i ∈ Finset.Icc k (k + m), ((i : ℤ) + 1 - k) = ((m : ℤ) + 1) * ((m : ℤ) + 2) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show k + (m + 1) = (k + m) + 1 by ring, Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast
    ring

theorem key (j n : ℕ) (h : 2 * j < n) :
    2 * T n (n - j) = ((j : ℤ) + 1) * ((j : ℤ) + 2) := by
  unfold T
  have hs : ∑ i ∈ Finset.Icc (n - j) n, ((i : ℤ) + 1 - ((n - j : ℕ) : ℤ)) * mertens (n / i)
      = ∑ i ∈ Finset.Icc (n - j) n, ((i : ℤ) + 1 - ((n - j : ℕ) : ℤ)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hd : n / i = 1 := by
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hd, mertens_one, mul_one]
  rw [hs]
  have := tri (n - j) j
  rwa [show n - j + j = n by omega] at this

end OMA.A134543Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a134543.main := by
  intro j
  apply tendsto_const_nhds.congr'
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨2 * j + 1, fun n hn => ?_⟩
  have h := congrArg (Int.cast : ℤ → ℝ) (OMA.A134543Proof.key j n (by omega))
  push_cast at h
  linarith
