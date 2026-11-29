import OMAStatements.S_oeis_a209998
import Mathlib

/-!
Proof of Kimberling's conjecture on OEIS A209998: the penultimate coefficient of `v(n,x)` is
`A199923(n-1) = 2(n+1)3^(n-3)`.

Write `U m k`, `V m k` for the coefficients of `x^k` in `u(m+1,x)`, `v(m+1,x)`. Both have degree
`m`. Tracking the top two coefficients through the recurrence gives `U m m = V m m = 3^m` and
`U (j+1) j + 2 V (j+1) j = (2j+5) 3^j`, hence `3 V (j+1) j = 2(j+3) 3^j`.

For A199923, `Q j = Sum_{k < 3^j} gcd(k, 3^j)` satisfies `Q (j+1) = 3 Q j + 2 * 3^j` (split `k`
by its residue mod 3), so `3 Q j = (2j+3) 3^j` and `3 A199923 (j+1) = 3 (Q j + 3^j) = 2(j+3) 3^j`.
-/

namespace OMA.A209998Proof

open OMA.S_oeis_a209998

theorem U_succ (m k : ℕ) (hk : k ≠ 0) :
    (uv (m + 1)).1 k = (uv m).1 (k - 1) + 2 * (uv m).2 (k - 1) := by
  simp [uv, hk]

theorem V_succ (m k : ℕ) (hk : k ≠ 0) :
    (uv (m + 1)).2 k = (uv m).1 (k - 1) + 2 * (uv m).2 (k - 1) + (uv m).1 k := by
  simp [uv, hk]

/-- `u(m+1,x)` and `v(m+1,x)` have degree at most `m`. -/
theorem deg : ∀ m k, m < k → (uv m).1 k = 0 ∧ (uv m).2 k = 0 := by
  intro m
  induction m with
  | zero => intro k hk; simp [uv, show k ≠ 0 by omega]
  | succ m ih =>
    intro k hk
    have h1 := ih (k - 1) (by omega)
    have h2 := ih k (by omega)
    rw [U_succ m k (by omega), V_succ m k (by omega), h1.1, h1.2, h2.1]
    simp

theorem top : ∀ j, (uv (j + 1)).1 (j + 1) = 3 ^ (j + 1) ∧ (uv (j + 1)).2 (j + 1) = 3 ^ (j + 1) ∧
    (uv (j + 1)).1 j + 2 * (uv (j + 1)).2 j = (2 * j + 5) * 3 ^ j := by
  intro j
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hd := deg (j + 1) (j + 2) (by omega)
    rw [U_succ (j + 1) (j + 1 + 1) (by omega), V_succ (j + 1) (j + 1 + 1) (by omega),
      U_succ (j + 1) (j + 1) (by omega), V_succ (j + 1) (j + 1) (by omega),
      show j + 1 + 1 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega, h1, h2, hd.1]
    refine ⟨by ring, by ring, ?_⟩
    have : (uv (j + 1)).1 j + 2 * (uv (j + 1)).2 j = (2 * j + 5) * 3 ^ j := h3
    rw [this]
    ring

theorem penult (j : ℕ) : 3 * (uv (j + 1)).2 j = 2 * (j + 3) * 3 ^ j := by
  cases j with
  | zero => decide
  | succ j =>
    obtain ⟨h1, _, h3⟩ := top j
    rw [V_succ (j + 1) (j + 1) (by omega), show j + 1 - 1 = j by omega, h3, h1]
    ring

theorem sum_three (f : ℕ → ℕ) : ∀ M, ∑ k ∈ Finset.range (3 * M), f k =
    ∑ q ∈ Finset.range M, (f (3 * q) + f (3 * q + 1) + f (3 * q + 2)) := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 3 * (M + 1) = 3 * M + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- `Q j = Sum_{k < 3^j} gcd(k, 3^j)`. -/
def Q (j : ℕ) : ℕ := ∑ k ∈ Finset.range (3 ^ j), Nat.gcd k (3 ^ j)

theorem coprime_aux (r j : ℕ) (hr : ¬ 3 ∣ r) : Nat.gcd r (3 ^ j) = 1 := by
  have h : Nat.Coprime r 3 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hr)
  exact Nat.Coprime.pow_right j h

theorem Q_succ (j : ℕ) : Q (j + 1) = 3 * Q j + 2 * 3 ^ j := by
  rw [Q, pow_succ', sum_three, Q, Finset.mul_sum]
  have : ∀ q ∈ Finset.range (3 ^ j), Nat.gcd (3 * q) (3 * 3 ^ j) + Nat.gcd (3 * q + 1) (3 * 3 ^ j)
      + Nat.gcd (3 * q + 2) (3 * 3 ^ j) = 3 * Nat.gcd q (3 ^ j) + 2 := by
    intro q _
    rw [Nat.gcd_mul_left, ← pow_succ', coprime_aux (3 * q + 1) (j + 1) (by omega),
      coprime_aux (3 * q + 2) (j + 1) (by omega)]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
  simp [mul_comm]

theorem Q_closed : ∀ j, 3 * Q j = (2 * j + 3) * 3 ^ j := by
  intro j
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Q_succ, pow_succ]
    nlinarith [ih]

theorem A_closed (j : ℕ) : 3 * A199923 (j + 1) = 2 * (j + 3) * 3 ^ j := by
  have : A199923 (j + 1) = Q j + 3 ^ j := by
    simp only [A199923, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, Q]
    rw [Finset.sum_range_succ, Nat.gcd_self]
  rw [this, mul_add, Q_closed]
  ring

end OMA.A209998Proof

open OMA.S_oeis_a209998 OMA.A209998Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a209998.main := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  have h1 := penult j
  have h2 := A_closed j
  rw [T, show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega]
  omega
