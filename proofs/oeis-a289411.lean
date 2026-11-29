import OMAStatements.S_oeis_a289411
import Mathlib

/-!
Proof of the symmetry conjecture of OEIS A289411: for k > 0 and m = 10^k/2 - 1,
a(m - i) = a(m + i) for 0 <= i <= m.

Let D(x) = s(5x) - s(x), s the decimal digit sum. Writing x = 10q + r with a last digit r,
5x = 10(5q + r/2) + 5(r mod 2), and adding r/2 <= 4 to 5q (last digit 0 or 5) makes no
carry, so D(10q + r) = 5(r mod 2) + r/2 - r + D(q). For the nines complement
y = 10^k - 1 - x of a k-digit x the last digits r and 9 - r contribute opposite amounts,
so by induction on k, D(x) + D(y) = 0, and the summands of a at x and y are opposite.
Since (m - i) + (m + i + 1) = 10^k - 1, induction on i gives the symmetry.
-/

namespace OMA.A289411Proof

open OMA.S_oeis_a289411

theorem ds_step (n : ℕ) : A007953 n = n % 10 + A007953 (n / 10) := by
  unfold A007953
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · rw [Nat.digits_def' (by norm_num) h]
    simp

/-- D(x) = s(5x) - s(x). -/
def D (x : ℕ) : ℤ := (A007953 (5 * x) : ℤ) - (A007953 x : ℤ)

theorem D_step (q r : ℕ) (hr : r < 10) :
    D (10 * q + r) = 5 * ((r % 2 : ℕ) : ℤ) + ((r / 2 : ℕ) : ℤ) - (r : ℤ) + D q := by
  unfold D
  have h1 := ds_step (5 * (10 * q + r))
  have h2 := ds_step (10 * q + r)
  have h3 := ds_step (5 * (10 * q + r) / 10)
  have h4 := ds_step (5 * q)
  have e1 : 5 * (10 * q + r) % 10 = 5 * (r % 2) := by omega
  have e2 : 5 * (10 * q + r) / 10 % 10 = 5 * q % 10 + r / 2 := by omega
  have e3 : 5 * (10 * q + r) / 10 / 10 = 5 * q / 10 := by omega
  have e4 : (10 * q + r) % 10 = r := by omega
  have e5 : (10 * q + r) / 10 = q := by omega
  rw [e1] at h1
  rw [e2, e3] at h3
  rw [e4, e5] at h2
  rw [h1, h3, h2, h4]
  push_cast
  ring

theorem D_compl : ∀ k x : ℕ, x < 10 ^ k → D x + D (10 ^ k - 1 - x) = 0 := by
  intro k
  induction k with
  | zero =>
    intro x hx
    have : x = 0 := by simpa using hx
    subst this
    simp [D, A007953]
  | succ k ih =>
    intro x hx
    have hp : 0 < 10 ^ k := by positivity
    have hpow : 10 ^ (k + 1) = 10 * 10 ^ k := by ring
    have hq : x / 10 < 10 ^ k := by omega
    have hx' : x = 10 * (x / 10) + x % 10 := by omega
    have hy : 10 ^ (k + 1) - 1 - x = 10 * (10 ^ k - 1 - x / 10) + (9 - x % 10) := by omega
    rw [hy, hx', D_step _ _ (by omega), D_step _ _ (by omega)]
    have := ih (x / 10) hq
    have hr : x % 10 < 10 := Nat.mod_lt _ (by norm_num)
    rw [show (10 * (x / 10) + x % 10) / 10 = x / 10 by omega,
      show (10 * (x / 10) + x % 10) % 10 = x % 10 by omega]
    generalize x % 10 = r at hr ⊢
    interval_cases r <;> simp <;> linarith

theorem a_succ (n : ℕ) : a (n + 1) = a n + Int.sign (D (n + 1)) := by
  unfold a D
  rw [Finset.sum_range_succ]

theorem main' : ∀ k : ℕ, 0 < k → ∀ i : ℕ, i ≤ 10 ^ k / 2 - 1 →
    a (10 ^ k / 2 - 1 - i) = a (10 ^ k / 2 - 1 + i) := by
  intro k hk
  have hev : 10 ^ k % 2 = 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ]; omega
  have hpos : 2 ≤ 10 ^ k := by
    calc 2 ≤ 10 ^ 1 := by norm_num
      _ ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  set m := 10 ^ k / 2 - 1 with hm
  have h2m : 2 * m + 2 = 10 ^ k := by omega
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    have hc := D_compl k (m - i) (by omega)
    rw [show 10 ^ k - 1 - (m - i) = m + i + 1 by omega] at hc
    have hs1 : a (m + (i + 1)) = a (m + i) + Int.sign (D (m + i + 1)) := by
      rw [show m + (i + 1) = (m + i) + 1 by omega, a_succ]
    have hs2 : a (m - i) = a (m - (i + 1)) + Int.sign (D (m - i)) := by
      rw [show m - i = (m - (i + 1)) + 1 by omega, a_succ]
    have hneg : D (m + i + 1) = - D (m - i) := by linarith
    rw [hs1, ← ih', hs2, hneg, Int.sign_neg]
    ring

end OMA.A289411Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a289411.main := OMA.A289411Proof.main'
