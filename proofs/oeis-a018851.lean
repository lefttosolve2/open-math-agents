import OMAStatements.S_oeis_a018851
import Mathlib

-- Problem: A018851: a(n)^2 is smallest square beginning with n.
-- Source: https://oeis.org/A018851
-- Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)
-- Proves: for every n ≥ 1, d(n) ≤ 3 + floor(log10(n / 25)), where d(n) (A272677) is the
-- number with n * 10^d ≤ A018851(n)^2 < (n + 1) * 10^d.

namespace OMA.A018851Proof

open OMA.S_oeis_a018851

/-- Key lemma: with `J = ⌊log₁₀ (40 n)⌋` there is a square in `[n * 10^J, (n + 1) * 10^J)`. -/
theorem key (n : ℕ) :
    ∃ s : ℕ, n * 10 ^ Nat.log 10 (40 * n) ≤ s ^ 2 ∧
      s ^ 2 < (n + 1) * 10 ^ Nat.log 10 (40 * n) := by
  have h1 : 40 * n < 10 ^ (Nat.log 10 (40 * n) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) (40 * n)
  generalize Nat.log 10 (40 * n) = J at h1 ⊢
  have hP : 0 < 10 ^ J := pow_pos (by norm_num) J
  rw [pow_succ] at h1
  generalize 10 ^ J = P at h1 hP ⊢
  have h4 : 4 * n < P := by omega
  have hr1 : Nat.sqrt (n * P) ^ 2 ≤ n * P := Nat.sqrt_le' (n * P)
  have hr2 : n * P < (Nat.sqrt (n * P) + 1) ^ 2 := Nat.lt_succ_sqrt' (n * P)
  generalize Nat.sqrt (n * P) = r at hr1 hr2
  have h2r : 2 * r < P := by
    by_contra hcon
    have hc : P ≤ 2 * r := not_lt.mp hcon
    have e1 : P * P ≤ (2 * r) * (2 * r) := Nat.mul_le_mul hc hc
    have e2 : 4 * n * P < P * P := Nat.mul_lt_mul_of_pos_right h4 hP
    nlinarith [e1, e2, hr1]
  rcases Nat.lt_or_ge (r ^ 2) (n * P) with hlt | hge
  · refine ⟨r + 1, hr2.le, ?_⟩
    nlinarith [hlt, h2r]
  · refine ⟨r, hge, ?_⟩
    nlinarith [hr1, hP]

/-- `d(n) ≤ ⌊log₁₀ (40 n)⌋` for `n ≥ 1`. -/
theorem d_le (n : ℕ) (hn : 1 ≤ n) : d n ≤ Nat.log 10 (40 * n) := by
  obtain ⟨s, hs1, hs2⟩ := key n
  generalize Nat.log 10 (40 * n) = J at hs1 hs2 ⊢
  have hne : {s : ℕ | ∃ j : ℕ, n * 10 ^ j ≤ s ^ 2 ∧ s ^ 2 < (n + 1) * 10 ^ j}.Nonempty :=
    ⟨s, J, hs1, hs2⟩
  have hmem : ∃ j : ℕ, n * 10 ^ j ≤ a n ^ 2 ∧ a n ^ 2 < (n + 1) * 10 ^ j :=
    Nat.sInf_mem hne
  have hle : a n ≤ s := by
    unfold a
    exact Nat.sInf_le ⟨J, hs1, hs2⟩
  obtain ⟨j, hj1, hj2⟩ := hmem
  have hdj : d n ≤ j := by
    unfold d
    exact Nat.sInf_le ⟨hj1, hj2⟩
  by_contra hcon
  have hc : J < d n := not_le.mp hcon
  have hJj : J + 1 ≤ j := by omega
  have h10 : 10 ^ (J + 1) ≤ 10 ^ j := Nat.pow_le_pow_right (by norm_num) hJj
  have hsq : a n ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hle 2
  have hA : n * 10 ^ (J + 1) ≤ n * 10 ^ j := Nat.mul_le_mul_left n h10
  have hB : (n + 1) * 10 ^ J ≤ n * 10 ^ (J + 1) := by
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right (10 ^ J) hn, Nat.zero_le (n * 10 ^ J)]
  exact absurd
    (calc n * 10 ^ j ≤ a n ^ 2 := hj1
      _ ≤ s ^ 2 := hsq
      _ < (n + 1) * 10 ^ J := hs2
      _ ≤ n * 10 ^ (J + 1) := hB
      _ ≤ n * 10 ^ j := hA)
    (lt_irrefl _)

/-- `⌊log₁₀ (40 n)⌋ - 3 ≤ ⌊log₁₀ (n / 25)⌋` (in fact equality holds). -/
theorem bridge (n : ℕ) (hn : 1 ≤ n) :
    (Nat.log 10 (40 * n) : ℤ) - 3 ≤ ⌊Real.logb 10 ((n : ℝ) / 25)⌋ := by
  have hJ : 10 ^ Nat.log 10 (40 * n) ≤ 40 * n := Nat.pow_log_le_self 10 (by omega)
  generalize Nat.log 10 (40 * n) = J at hJ ⊢
  have hJ' : (10 : ℝ) ^ J ≤ 40 * (n : ℝ) := by exact_mod_cast hJ
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn' : (0 : ℝ) < (n : ℝ) / 25 := div_pos hn0 (by norm_num)
  rw [Int.le_floor, Real.le_logb_iff_rpow_le (by norm_num) hn', Real.rpow_intCast,
    zpow_sub₀ (by norm_num : (10 : ℝ) ≠ 0), zpow_natCast]
  have h3 : (10 : ℝ) ^ (3 : ℤ) = 1000 := by norm_num
  rw [h3]
  linarith

theorem dmax_upper : ∀ n : ℕ, 1 ≤ n → (d n : ℤ) ≤ 3 + ⌊Real.logb 10 ((n : ℝ) / 25)⌋ := by
  intro n hn
  have h1 : (d n : ℤ) ≤ (Nat.log 10 (40 * n) : ℤ) := by exact_mod_cast d_le n hn
  have h2 := bridge n hn
  linarith

end OMA.A018851Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a018851.main := OMA.A018851Proof.dmax_upper
