import OMAReductions.R_Erdos457_erdos_457_variants_one_sub_R2
import Mathlib

-- READY step Erdos457.erdos_457.variants.one_sub.R2.H1 | PR 116510 | by LB1 (claude-code, claude-opus-5-5)


open Filter Topology Real

namespace LB1b10ns

lemma p5 (n : ℕ) : ((n : ℝ) ^ ((8 : ℝ) / 5)) ^ 5 = (n : ℝ) ^ 8 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

lemma natlog_le (m : ℕ) (hm : m ≠ 0) : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log m := by
  have h : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm
  have h' : ((2 : ℝ) ^ Nat.log 2 m) ≤ (m : ℝ) := by exact_mod_cast h
  have := Real.log_le_log (by positivity) h'
  rwa [Real.log_pow] at this

lemma loglog_bound (n : ℕ) (hn : 2 ^ 16 ≤ n) :
    (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n ∧
    (Nat.log 2 (Nat.log 2 n) : ℝ) * Real.log 2 ≤ 2 * Real.log (Real.log n) ∧
    3 ≤ Real.log n ∧ 1 ≤ Real.log (Real.log n) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn0' : n ≠ 0 := by omega
  have hnR : (2 : ℝ) ^ 16 ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnR
  have hlogn : 3 ≤ Real.log n := by
    have := Real.log_le_log (by positivity) hnR
    rw [Real.log_pow] at this
    push_cast at this
    linarith [Real.log_two_gt_d9]
  have hll : 1 ≤ Real.log (Real.log n) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hm16 : 16 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  have hm0 : Nat.log 2 n ≠ 0 := by omega
  have hmR := natlog_le n hn0'
  have hL := natlog_le (Nat.log 2 n) hm0
  have hmpos : (0 : ℝ) < (Nat.log 2 n : ℝ) := by exact_mod_cast (by omega : 0 < Nat.log 2 n)
  have h1 : Real.log (Nat.log 2 n : ℝ) ≤ Real.log (Real.log n / Real.log 2) :=
    Real.log_le_log hmpos (by rw [le_div_iff₀ hl2]; exact hmR)
  rw [Real.log_div (by linarith) hl2.ne'] at h1
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 hl2)
  rw [Real.log_inv] at h2
  have h3 : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hl2 (by norm_num)]
    linarith [Real.log_two_gt_d9]
  refine ⟨hmR, ?_, hlogn, hll⟩
  linarith

end LB1b10ns
theorem LB1e576 (ex : ℕ → ℕ) :
    (∃ a b : ℕ, 0 < a ∧ ∀ᶠ n : ℕ in Filter.atTop, n ^ 8 ≤ a ^ 5 * ex n ^ 5 ∧ ex n ^ 5 ≤ b ^ 5 * n ^ 8) →
      ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
        c * (n : ℝ) ^ ((8 : ℝ) / 5) ≤ (ex n : ℝ) ∧ (ex n : ℝ) ≤ C * (n : ℝ) ^ ((8 : ℝ) / 5) := by
  rintro ⟨a, b, ha, h⟩
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  refine ⟨1 / (a : ℝ), by positivity, (b : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [h] with n ⟨h1, h2⟩
  have h1' : (n : ℝ) ^ 8 ≤ (a : ℝ) ^ 5 * (ex n : ℝ) ^ 5 := by exact_mod_cast h1
  have h2' : (ex n : ℝ) ^ 5 ≤ (b : ℝ) ^ 5 * (n : ℝ) ^ 8 := by exact_mod_cast h2
  have hp := LB1b10ns.p5 n
  have hnn : (0 : ℝ) ≤ (n : ℝ) ^ ((8 : ℝ) / 5) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  constructor
  · refine (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg _) (by norm_num : (5 : ℕ) ≠ 0)).1 ?_
    rw [mul_pow, hp, one_div, inv_pow, inv_mul_le_iff₀ (by positivity)]
    exact h1'
  · refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num : (5 : ℕ) ≠ 0)).1 ?_
    rw [mul_pow, hp]
    refine h2'.trans ?_
    have : (b : ℝ) ^ 5 ≤ ((b : ℝ) + 1) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg b) (by linarith) 5
    exact mul_le_mul_of_nonneg_right this (by positivity)

theorem LB1e457 (q : ℕ → ℝ → ℕ) :
    (∃ m : ℕ, ∀ᶠ n in Filter.atTop, ((m : ℝ) + 1) * (q n (Real.log n) : ℝ) < (m : ℝ) * Real.log n ^ 2) →
      ∃ ε > (0 : ℝ), ∀ᶠ n in Filter.atTop, (q n (Real.log n) : ℝ) < (1 - ε) * Real.log n ^ 2 := by
  rintro ⟨m, h⟩
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨1 / ((m : ℝ) + 1), by positivity, ?_⟩
  filter_upwards [h] with n hn
  have e : ((m : ℝ) + 1) * ((1 - 1 / ((m : ℝ) + 1)) * Real.log n ^ 2) = m * Real.log n ^ 2 := by
    field_simp
    ring
  exact lt_of_mul_lt_mul_left (e ▸ hn) hm.le


theorem LB1a346 (a : ℕ → ℕ) :
    (∃ C N : ℕ, ∀ n ≥ N, a n ≤ C * Nat.log 2 n * Nat.log 2 (Nat.log 2 n)) →
      (fun n ↦ (a n : ℝ)) =O[atTop] (fun n ↦ Real.log n * Real.log (Real.log n)) := by
  rintro ⟨C, N, h⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine Asymptotics.IsBigO.of_bound (2 * (C : ℝ) / (Real.log 2) ^ 2) ?_
  filter_upwards [eventually_ge_atTop (max N (2 ^ 16))] with n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn16 : 2 ^ 16 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hmR, hLR, hlogn, hll⟩ := LB1b10ns.loglog_bound n hn16
  have ha : (a n : ℝ) ≤ (C : ℝ) * (Nat.log 2 n : ℝ) * (Nat.log 2 (Nat.log 2 n) : ℝ) := by
    exact_mod_cast h n hnN
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (by linarith) (by linarith)),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hL0 : 0 ≤ (Nat.log 2 (Nat.log 2 n) : ℝ) * Real.log 2 := by positivity
  have e1 : (a n : ℝ) * (Real.log 2) ^ 2 ≤
      ((C : ℝ) * (Nat.log 2 n : ℝ) * (Nat.log 2 (Nat.log 2 n) : ℝ)) * (Real.log 2) ^ 2 :=
    mul_le_mul_of_nonneg_right ha (sq_nonneg _)
  have e3 : ((Nat.log 2 n : ℝ) * Real.log 2) * ((Nat.log 2 (Nat.log 2 n) : ℝ) * Real.log 2) ≤
      Real.log n * (2 * Real.log (Real.log n)) := mul_le_mul hmR hLR hL0 (by linarith)
  have e2 := mul_le_mul_of_nonneg_left e3 hC0
  nlinarith


theorem OMA.solution : OMA.R_Erdos457_erdos_457_variants_one_sub_R2.H1 := LB1e457 Erdos457.q
