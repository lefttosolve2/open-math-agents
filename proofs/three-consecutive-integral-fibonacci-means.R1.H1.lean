import OMAReductions.R_three_consecutive_integral_fibonacci_means_R1

/-!
# Four Fibonacci-Lucas factorizations of the numerator

Write a = F(2k) and b = F(2k+1). Cassini at an even index says
b² = a(a+b) + 1. Each of the four products below differs from
F(m+2) by exactly this unit.
-/

open Nat Finset

namespace FibProducts

private lemma sum_plus (m : ℕ) : (∑ j ∈ Icc 1 m, fib j) + 1 = fib (m+2) := by
  have h : range (m+1) = insert 0 (Icc 1 m) := by
    ext i
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [fib_succ_eq_succ_sum (m+1), h, sum_insert (by simp), fib_zero, zero_add]

private lemma cassini (k : ℕ) :
    fib (2*k+1)^2 = fib (2*k)*(fib (2*k)+fib (2*k+1)) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega, show 2*k+2+1 = 2*k+1+2 by omega,
      fib_add_two (n:=2*k+1), fib_add_two (n:=2*k)]
    nlinarith only [ih]

private def L (i : ℕ) := 2 * fib (i+1) - fib i

private lemma L1 (m : ℕ) : L (m+1) = 2*fib m + fib (m+1) := by
  unfold L
  rw [fib_add_two (n:=m)]
  omega

private lemma L2 (m : ℕ) : L (m+2) = fib m + 3*fib (m+1) := by
  rw [L1 (m+1), fib_add_two]
  omega

private lemma L3 (m : ℕ) : L (m+3) = 3*fib m + 4*fib (m+1) := by
  rw [L2 (m+1), fib_add_two]
  omega

private lemma split (k : ℕ) :
    fib (4*k+2) = fib (2*k) * L (2*k+2) + 1 ∧
    fib (4*k+3) = fib (2*k+2) * L (2*k+1) + 1 ∧
    fib (4*k+4) = fib (2*k+3) * L (2*k+1) + 1 ∧
    fib (4*k+5) = fib (2*k+2) * L (2*k+3) + 1 := by
  have h := cassini k
  have h2 : fib (2*k+2) = fib (2*k) + fib (2*k+1) := fib_add_two
  have h3 : fib (2*k+3) = fib (2*k+1) + fib (2*k+2) := fib_add_two
  rw [L1 (2*k), L2 (2*k), L3 (2*k)]
  rw [show 4*k+2 = 2*(2*k)+2 by omega, fib_two_mul_add_two (2*k),
      show 4*k+3 = 2*(2*k+1)+1 by omega, fib_two_mul_add_one (2*k+1),
      show 4*k+4 = 2*(2*k+1)+2 by omega, fib_two_mul_add_two (2*k+1),
      show 4*k+5 = 2*(2*k+2)+1 by omega, fib_two_mul_add_one (2*k+2)]
  change fib (2*k+1) * (2*fib (2*k)+fib (2*k+1)) = _ ∧
    fib (2*k+2)^2 + fib (2*k+1)^2 = _ ∧
    fib (2*k+2)*(2*fib (2*k+1)+fib (2*k+2)) = _ ∧
    fib (2*k+3)^2 + fib (2*k+2)^2 = _
  rw [h3,h2]
  exact ⟨by nlinarith only [h],by nlinarith only [h],by nlinarith only [h],by nlinarith only [h]⟩

private def idx (m : ℕ) := m/2 + if m%4 = 0 then 0 else if m%4 = 3 then 1 else 2

theorem factor (m : ℕ) : (∑ j ∈ Icc 1 m, fib j) = fib (idx m) * L (m+2-idx m) := by
  apply Nat.add_right_cancel (m:=1)
  rw [sum_plus]
  let k := m/4
  obtain ⟨a,b,c,d⟩ := split k
  have hm : m = 4*k ∨ m = 4*k+1 ∨ m = 4*k+2 ∨ m = 4*k+3 := by omega
  rcases hm with h|h|h|h
  · rw [h, show idx (4*k) = 2*k by unfold idx;split_ifs <;> omega,
      show 4*k+2-2*k = 2*k+2 by omega]
    exact a
  · rw [h, show idx (4*k+1) = 2*k+2 by unfold idx;split_ifs <;> omega,
      show 4*k+1+2-(2*k+2) = 2*k+1 by omega]
    exact b
  · rw [h, show idx (4*k+2) = 2*k+3 by unfold idx;split_ifs <;> omega,
      show 4*k+2+2-(2*k+3) = 2*k+1 by omega]
    exact c
  · rw [h, show idx (4*k+3) = 2*k+2 by unfold idx;split_ifs <;> omega,
      show 4*k+3+2-(2*k+2) = 2*k+3 by omega]
    exact d

end FibProducts

theorem OMA.solution : OMA.R_three_consecutive_integral_fibonacci_means_R1.H1 :=
  FibProducts.factor
