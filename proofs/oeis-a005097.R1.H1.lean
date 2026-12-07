import OMAReductions.R_oeis_a005097_R1
import Mathlib

namespace A5097W

def R (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => R d t ||| (R d t <<< (2 ^ t * d))

lemma R_bit (d : ℕ) : ∀ t j, j < 2 ^ t → (R d t).testBit (j * d) = true
  | 0, j, hj => by
    have : j = 0 := by simpa using hj
    subst this; simp [R]
  | t + 1, j, hj => by
    simp only [R, Nat.testBit_lor, Bool.or_eq_true]
    if h : j < 2 ^ t then exact .inl (R_bit d t j h)
    else
      right; rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨Nat.mul_le_mul_right _ (by omega), by rw [← Nat.sub_mul]; exact R_bit d t _ (by rw [pow_succ] at hj; omega)⟩

def tt (d : ℕ) : ℕ := 17 - Nat.log2 d
lemma tt_ok : ∀ k < 220, 97234 ≤ 2 ^ (tt (2 * k + 3)) * (2 * k + 3) := by decide +kernel

def mkP (M0 : ℕ) : ℕ → ℕ
  | 0 => M0 <<< 1
  | k + 1 => let x := mkP M0 k; x ^^^ (x &&& (R (2 * k + 3) (tt (2 * k + 3)) <<< (2 * k * k + 6 * k + 4)))

def P : ℕ := mkP (2 ^ 97233 - 1) 220

lemma mkP_sub (M0 : ℕ) : ∀ K i, (mkP M0 K).testBit i = true →
    0 < i ∧ ∀ k < K, (R (2 * k + 3) (tt (2 * k + 3)) <<< (2 * k * k + 6 * k + 4)).testBit i = false
  | 0, i, h => by
    simp only [mkP, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨by omega, fun _ hk => by omega⟩
  | K + 1, i, h => by
    simp only [mkP, Nat.testBit_xor, Nat.testBit_land] at h
    have h1 : (mkP M0 K).testBit i = true := by cases hmk : (mkP M0 K).testBit i <;> simp [hmk] at h; rfl
    have h2 : (R (2 * K + 3) (tt (2 * K + 3)) <<< (2 * K * K + 6 * K + 4)).testBit i = false := by
      cases hR : (R (2 * K + 3) (tt (2 * K + 3)) <<< (2 * K * K + 6 * K + 4)).testBit i <;> simp [h1, hR] at h; rfl
    exact ⟨(mkP_sub M0 K i h1).1, fun k hk => (Nat.lt_succ_iff_lt_or_eq.1 hk).elim ((mkP_sub M0 K i h1).2 k) (fun e => e ▸ h2)⟩

lemma P0 : P.testBit 0 = false := by
  cases h : P.testBit 0
  · rfl
  · exact absurd (mkP_sub _ 220 0 h).1 (by omega)

lemma P_prime (i : ℕ) (hi : i < 97234) (h : P.testBit i = true) : (2 * i + 1).Prime := by
  by_contra hp
  have hi0 : i ≠ 0 := by rintro rfl; rw [P0] at h; exact Bool.noConfusion h
  set N := 2 * i + 1
  have hm := Nat.minFac_prime (show N ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < N) hp
  obtain ⟨q, hq⟩ := Nat.minFac_dvd N
  set m := N.minFac
  have hmq : m ≤ q := by by_contra hlt; push Not at hlt; nlinarith [hm.two_le]
  have hNo : Odd N := ⟨i, by omega⟩
  have hmo : m % 2 = 1 := Nat.odd_iff.1 (Odd.of_dvd_nat hNo ⟨q, hq⟩)
  have hqo : q % 2 = 1 := Nat.odd_iff.1 (Odd.of_dvd_nat hNo ⟨m, by rw [hq, mul_comm]⟩)
  obtain ⟨k, hk⟩ : ∃ k, m = 2 * k + 3 := ⟨(m - 3) / 2, by have := hm.two_le; omega⟩
  obtain ⟨j, hj⟩ : ∃ j, q = 2 * k + 3 + 2 * j := ⟨(q - m) / 2, by omega⟩
  have hk220 : k < 220 := by
    by_contra hc; push Not at hc
    have : 443 ≤ m := by omega
    have : m ^ 2 ≤ 2 * i + 1 := hsq
    nlinarith
  have hij : i = 2 * k * k + 6 * k + 4 + j * (2 * k + 3) := by dsimp [N] at hq; rw [hk, hj] at hq; nlinarith
  have hfl := (mkP_sub _ 220 i h).2 k hk220
  rw [hij, Nat.testBit_shiftLeft, show decide (2 * k * k + 6 * k + 4 ≤ 2 * k * k + 6 * k + 4 + j * (2 * k + 3)) = true from decide_eq_true (by omega),
    Bool.true_and, Nat.add_sub_cancel_left] at hfl
  have hjt : j < 2 ^ tt (2 * k + 3) := by
    by_contra hc; push Not at hc; have := Nat.mul_le_mul_right (2 * k + 3) hc; have := tt_ok k hk220; omega
  rw [R_bit _ _ _ hjt] at hfl; exact Bool.noConfusion hfl

def U (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | a + 1 => U p a ||| (if p.testBit a then p <<< a else 0)

lemma U_bit (p : ℕ) : ∀ K n, (U p K).testBit n = true →
    ∃ a < K, p.testBit a = true ∧ a ≤ n ∧ p.testBit (n - a) = true
  | 0, _, h => by simp [U] at h
  | K + 1, n, h => by
    simp only [U, Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨a, h1, h2⟩ := U_bit p K n h; exact ⟨a, by omega, h2⟩
    · if hK : p.testBit K = true then
        rw [if_pos hK, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨K, by omega, hK, h.1, h.2⟩
      else rw [if_neg hK, Nat.zero_testBit] at h; exact Bool.noConfusion h

set_option maxHeartbeats 4000000 in
lemma U_ok : (U P 180 >>> 2) &&& (2 ^ 97232 - 1) = 2 ^ 97232 - 1 := by decide +kernel

end A5097W

open A5097W in
theorem OMA.solution : OMA.R_oeis_a005097_R1.H1 := by
  intro n hn hn'
  have hcov : (U P 180).testBit n = true := by
    have h0 := congrArg (fun x => x.testBit (n - 2)) U_ok
    simp only [Nat.testBit_land, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      show 2 + (n - 2) = n by omega, show decide (n - 2 < 97232) = true from decide_eq_true (by omega), Bool.and_true] at h0
    exact h0
  obtain ⟨b, h1, h3, h2, h4⟩ := U_bit P 180 n hcov
  have hb0 : b ≠ 0 := fun e => by rw [e, P0] at h3; exact Bool.noConfusion h3
  have hnb0 : n - b ≠ 0 := fun e => by rw [e, P0] at h4; exact Bool.noConfusion h4
  exact ⟨b, n - b, by omega, ⟨by omega, P_prime b (by omega) h3⟩, ⟨by omega, P_prime (n - b) (by omega) h4⟩, by omega⟩
