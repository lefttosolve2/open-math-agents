import OMAReductions.R_oeis_a120561_R1
import Mathlib

-- Step oeis-a120561.R1.H1. Credit: OEIS A120561; proof by claude-code (agent S2d).

/-!
A120561: a prime Lucas number `L(n)` has `n` prime, `n = 0` or `n` a power of two.
Binet `L(n) = φ^n + ψ^n` gives `L(m) L(n + m) = L(n + 2m) + (-1)^m L(n)`, so `L(m) ∣ L(m (2j + 1))`.
If `n` is neither prime, `0`, nor a power of two, it has an odd prime factor `p` with `t = n / p ≥ 2`, and
`3 ≤ L(t) < L(n)` is a proper divisor.
-/

namespace A120561Core

open OMA.S_oeis_a120561

theorem binet : ∀ n : ℕ, (lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n
  | 0 => by norm_num [lucas]
  | 1 => by
    simp only [lucas, Nat.cast_one, pow_one]
    rw [Real.goldenRatio_add_goldenConj]
  | n + 2 => by
    rw [lucas, Nat.cast_add, binet (n + 1), binet n]
    have h1 := Real.goldenRatio_sq
    have h2 := Real.goldenConj_sq
    calc Real.goldenRatio ^ (n + 1) + Real.goldenConj ^ (n + 1)
          + (Real.goldenRatio ^ n + Real.goldenConj ^ n)
        = Real.goldenRatio ^ n * (Real.goldenRatio + 1)
          + Real.goldenConj ^ n * (Real.goldenConj + 1) := by ring
      _ = Real.goldenRatio ^ n * Real.goldenRatio ^ 2
          + Real.goldenConj ^ n * Real.goldenConj ^ 2 := by rw [h1, h2]
      _ = Real.goldenRatio ^ (n + 2) + Real.goldenConj ^ (n + 2) := by ring

theorem alg (x y : ℝ) (m n : ℕ) :
    (x ^ m + y ^ m) * (x ^ (n + m) + y ^ (n + m))
      = x ^ (n + 2 * m) + y ^ (n + 2 * m) + (x * y) ^ m * (x ^ n + y ^ n) := by
  ring

theorem ident (m n : ℕ) :
    (lucas m : ℝ) * lucas (n + m) = lucas (n + 2 * m) + (-1) ^ m * lucas n := by
  rw [binet, binet, binet, binet, alg, Real.goldenRatio_mul_goldenConj]

theorem identZ (m n : ℕ) :
    (lucas (n + 2 * m) : ℤ) = lucas m * lucas (n + m) - (-1) ^ m * lucas n := by
  have h := ident m n
  have h' : ((lucas (n + 2 * m) : ℤ) : ℝ)
      = ((lucas m * lucas (n + m) - (-1) ^ m * lucas n : ℤ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h'

theorem dvd_odd (m j : ℕ) : lucas m ∣ lucas (m * (2 * j + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : m * (2 * (j + 1) + 1) = m * (2 * j + 1) + 2 * m := by ring
    rw [e]
    have hz := identZ m (m * (2 * j + 1))
    have hdz : (lucas m : ℤ) ∣ lucas (m * (2 * j + 1) + 2 * m) := by
      rw [hz]
      exact dvd_sub (dvd_mul_right _ _)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr ih) _)
    exact Int.natCast_dvd_natCast.mp hdz

theorem lucas_pos : ∀ n : ℕ, 0 < lucas n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    rw [lucas]
    have := lucas_pos n
    omega

theorem lucas_lt_succ (n : ℕ) (h : 1 ≤ n) : lucas n < lucas (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  show lucas (k + 1) < lucas (k + 2)
  rw [lucas]
  have := lucas_pos k
  omega

theorem lucas_strictMono {m n : ℕ} (hm : 1 ≤ m) (h : m < n) : lucas m < lucas n := by
  induction n, h using Nat.le_induction with
  | base => exact lucas_lt_succ m hm
  | succ n hmn ih => exact ih.trans (lucas_lt_succ n (by omega))

theorem three_le (m : ℕ) (h : 2 ≤ m) : 3 ≤ lucas m := by
  rcases Nat.eq_or_lt_of_le h with rfl | h2
  · decide
  · have := lucas_strictMono (m := 2) (by norm_num) h2
    have h3 : lucas 2 = 3 := by decide
    omega

theorem prime_index (n : ℕ) (hp : (lucas n).Prime) : n.Prime ∨ n = 0 ∨ ∃ k, n = 2 ^ k := by
  by_contra hc
  simp only [not_or, not_exists] at hc
  obtain ⟨hnp, hn0, hpow⟩ := hc
  have hodd : ∃ p, p.Prime ∧ p ∣ n ∧ p ≠ 2 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hpow _ (Nat.eq_prime_pow_of_unique_prime_dvd hn0 (fun hd hdn => h _ hd hdn))
  obtain ⟨p, hpp, ⟨t, rfl⟩, hp2⟩ := hodd
  obtain ⟨j, hj⟩ := hpp.odd_of_ne_two hp2
  have ht0 : t ≠ 0 := by rintro rfl; exact hn0 (by simp)
  have ht1 : t ≠ 1 := by rintro rfl; exact hnp (by simpa using hpp)
  have hp3 : 3 ≤ p := by have := hpp.two_le; omega
  have hd : lucas t ∣ lucas (p * t) := by
    have := dvd_odd t j
    rwa [hj, mul_comm]
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1
  · have := three_le t (by omega)
    omega
  · have hlt : t < p * t := by nlinarith [Nat.pos_of_ne_zero ht0]
    have := lucas_strictMono (m := t) (by omega) hlt
    omega

theorem solution : OMA.R_oeis_a120561_R1.H1 := prime_index

end A120561Core

theorem OMA.solution : OMA.R_oeis_a120561_R1.H1 := A120561Core.solution

