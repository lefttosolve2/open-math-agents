import OMAReductions.R_oeis_a181901_R1
import Mathlib

-- Step oeis-a181901.R1.H1. Credit: OEIS A181901 (Zhi-Wei Sun's upper bound); proof by
-- claude-code (agent S4b).

/-!
Write `p_k` for the `k`-th prime and `s_k = ∑_{j ≤ k} (-1)^(k-j) p_j`, so `s_0 = 0` and
`s_(k+1) = p_(k+1) - s_k`. Hence `s_(t+2) = s_t + (p_(t+2) - p_(t+1))`. For `t ≥ 1` this gap is
positive and even, since both primes are odd. From `s_1 = 2` and `s_2 = 1`:
* `s_k ≥ 1` and `s_k ≤ p_k` for `k ≥ 1`;
* `s_k ≡ k + 1 (mod 2)`;
* `s_i < s_k` when `1 ≤ i < k` and `k - i` is even.

Let `q = p_(n+1)`, an odd prime with `p_k < q` for `k ≤ n`, and let `1 ≤ i < k ≤ n`. If
`q ∣ 2 s_k^2 - 2 s_i^2 = 2 (s_k - s_i)(s_k + s_i)`, then `q` divides one factor (`q ∤ 2`).
* If `k - i` is even, then `0 < s_k - s_i < q`, and `s_k + s_i` is even with `0 < s_k + s_i < 2q`,
  so it is not `q`.
* If `k - i` is odd, then `s_k - s_i` is odd and `|s_k - s_i| < q`, and
  `0 < s_k + s_i ≤ s_k + s_(k-1) = p_k < q`.

Both cases are impossible, so `q` separates, and `a n ≤ q` by `Nat.sInf_le`.
-/

namespace OMA.S4bA181901

open OMA.S_oeis_a181901

theorem s_zero : s 0 = 0 := by simp [s]

theorem s_succ (k : ℕ) : s (k + 1) = (p (k + 1) : ℤ) - s k := by
  unfold s
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
  have h : ∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k + 1 - j) * (p j : ℤ) =
      -∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k - j) * (p j : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
    ring
  rw [h, Nat.sub_self, pow_zero, one_mul]
  ring

theorem s_two (t : ℕ) : s (t + 2) = s t + ((p (t + 2) : ℤ) - p (t + 1)) := by
  rw [s_succ (t + 1), s_succ t]
  ring

theorem p_lt {i j : ℕ} (hi : 1 ≤ i) (h : i < j) : p i < p j := by
  unfold p
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

theorem p_prime (i : ℕ) : (p i).Prime := Nat.prime_nth_prime _

theorem p_one : p 1 = 2 := Nat.nth_prime_zero_eq_two

theorem p_two : p 2 = 3 := Nat.nth_prime_one_eq_three

theorem p_odd {i : ℕ} (hi : 2 ≤ i) : p i % 2 = 1 := by
  have h2 : p 1 < p i := p_lt (le_refl 1) (by omega)
  rw [p_one] at h2
  exact Nat.odd_iff.mp ((p_prime i).odd_of_ne_two (by omega))

theorem s_one : s 1 = 2 := by
  rw [s_succ 0, s_zero, p_one]
  norm_num

theorem s_two' : s 2 = 1 := by
  rw [s_succ 1, s_one, p_two]
  norm_num

/-- Gap facts for `t ≥ 1`: `s (t + 2) - s t` is positive and even. -/
theorem gap (t : ℕ) (ht : 1 ≤ t) : 0 < s (t + 2) - s t ∧ (s (t + 2) - s t) % 2 = 0 := by
  rw [s_two]
  have hlt := p_lt (show 1 ≤ t + 1 by omega) (show t + 1 < t + 2 by omega)
  have ho1 := p_odd (show 2 ≤ t + 1 by omega)
  have ho2 := p_odd (show 2 ≤ t + 2 by omega)
  omega

/-- Within one parity class the `s` strictly increase, with even differences. -/
theorem mono (i : ℕ) (hi : 1 ≤ i) :
    ∀ m : ℕ, 1 ≤ m → s i < s (i + 2 * m) ∧ (s (i + 2 * m) - s i) % 2 = 0
  | 0, h => absurd h (by omega)
  | 1, _ => by
    have := gap i hi
    rw [show i + 2 * 1 = i + 2 by omega]
    omega
  | m + 2, _ => by
    have ih := mono i hi (m + 1) (by omega)
    have hg := gap (i + 2 * (m + 1)) (by omega)
    rw [show i + 2 * (m + 2) = i + 2 * (m + 1) + 2 by omega]
    omega

theorem bounds : ∀ k : ℕ, 1 ≤ k → 1 ≤ s k ∧ s k % 2 = ((k + 1) % 2 : ℕ)
  | 0, h => absurd h (by omega)
  | 1, _ => by rw [s_one]; norm_num
  | 2, _ => by rw [s_two']; norm_num
  | k + 3, _ => by
    have ih := bounds (k + 1) (by omega)
    have hg := gap (k + 1) (by omega)
    rw [show k + 3 = k + 1 + 2 by omega]
    push_cast at ih ⊢
    omega

theorem le_p (k : ℕ) (hk : 1 ≤ k) : s k ≤ (p k : ℤ) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  rw [s_succ]
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h
    rw [s_zero]
    omega
  · have := (bounds t h).1
    omega

theorem no_mult (q x : ℤ) (hq : 0 < q) (h1 : x ≠ 0) (h2 : -q < x) (h3 : x < q)
    (hd : q ∣ x) : False := by
  obtain ⟨c, rfl⟩ := hd
  rcases lt_trichotomy c 0 with hc | hc | hc
  · nlinarith
  · exact h1 (by rw [hc, mul_zero])
  · nlinarith

theorem eq_of_mult (q x : ℤ) (hq : 0 < q) (h2 : 0 < x) (h3 : x < 2 * q) (hd : q ∣ x) :
    x = q := by
  obtain ⟨c, rfl⟩ := hd
  have hc1 : 0 < c := by
    by_contra h
    push Not at h
    nlinarith
  have hc2 : c < 2 := by
    by_contra h
    push Not at h
    nlinarith
  have : c = 1 := by omega
  rw [this, mul_one]

theorem separates (n : ℕ) (hn : 1 ≤ n) : Separates n (p (n + 1)) := by
  intro i k hi hik hkn hmod
  have hq := p_prime (n + 1)
  have hqodd := p_odd (show 2 ≤ n + 1 by omega)
  have hq3 : 3 ≤ p (n + 1) := by
    have := p_lt (le_refl 1) (show 1 < n + 1 by omega)
    rw [p_one] at this
    omega
  have hpk : p k < p (n + 1) := p_lt (by omega) (by omega)
  have hpi : p i < p k := p_lt hi hik
  have hsk := le_p k (by omega)
  have hsi := le_p i hi
  have bk := bounds k (by omega)
  have bi := bounds i hi
  have hd : (p (n + 1) : ℤ) ∣ 2 * ((s k - s i) * (s k + s i)) := by
    have := hmod.dvd
    have he : 2 * s k ^ 2 - 2 * s i ^ 2 = 2 * ((s k - s i) * (s k + s i)) := by ring
    rwa [he] at this
  have hpr := Nat.prime_iff_prime_int.mp hq
  rcases hpr.dvd_or_dvd hd with h2 | h
  · have := Int.le_of_dvd (by norm_num) h2
    omega
  rcases hpr.dvd_or_dvd h with hm | hp
  · -- `q ∣ s k - s i`
    apply no_mult _ _ (by omega) _ (by omega) (by omega) hm
    obtain ⟨m, hm'⟩ : ∃ m, k = i + m := ⟨k - i, by omega⟩
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · have := mono i hi r (by omega)
      rw [show i + 2 * r = k by omega] at this
      omega
    · push_cast at bk bi
      omega
  · -- `q ∣ s k + s i`
    have hx := eq_of_mult _ _ (by omega) (by omega) (by omega) hp
    obtain ⟨m, hm'⟩ : ∃ m, k = i + m := ⟨k - i, by omega⟩
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · push_cast at bk bi
      omega
    · -- `k - 1 = i + 2 r`, so `s i ≤ s (k - 1)` and `s k + s (k - 1) = p k`
      have hrec := s_succ (k - 1)
      rw [show k - 1 + 1 = k by omega] at hrec
      have hle : s i ≤ s (k - 1) := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · rw [show k - 1 = i by omega]
        · have := mono i hi r h0
          rw [show i + 2 * r = k - 1 by omega] at this
          omega
      omega

end OMA.S4bA181901

open OMA.S_oeis_a181901 OMA.S4bA181901 in
theorem OMA.solution : OMA.R_oeis_a181901_R1.H1 := by
  intro n hn
  exact Nat.sInf_le ⟨(p_prime (n + 1)).pos, separates n hn⟩

