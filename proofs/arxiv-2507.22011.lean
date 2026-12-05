import OMAStatements.S_arxiv_2507_22011
import Mathlib

namespace Aux2507

open Finset OMA.S_arxiv_2507_22011

def T (n : ℕ) : ℕ := n * (n + 1) / 2

lemma two_T (n : ℕ) : 2 * T n = n * (n + 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)

lemma T_succ (n : ℕ) : T (n + 1) = T n + (n + 1) := by
  have h1 := two_T n
  have h2 := two_T (n + 1)
  have h3 : 2 * T (n + 1) = 2 * (T n + (n + 1)) := by
    rw [h2, Nat.mul_add 2 (T n) (n + 1), h1]; ring
  omega

lemma P_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) : 0 < qPoch q k :=
  Finset.prod_pos fun r _ => sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero r))

lemma P_succ (q : ℝ) (k : ℕ) : qPoch q (k + 1) = qPoch q k * (1 - q ^ (k + 1)) :=
  Finset.prod_range_succ _ _

noncomputable def g (q y : ℝ) (b j : ℕ) : ℝ :=
  (-1) ^ b * q ^ T b * y ^ b / (qPoch q j * qPoch q b)

lemma qb {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (y : ℝ) (N : ℕ) :
    (∑ ij ∈ antidiagonal N, g q y ij.1 ij.2) * qPoch q N =
      ∏ r ∈ range N, (1 - y * q ^ (r + 1)) := by
  induction N with
  | zero => simp [g, qPoch, T]
  | succ N ih =>
    rw [Finset.prod_range_succ, ← ih, P_succ]
    have key : (∑ ij ∈ antidiagonal (N + 1), g q y ij.1 ij.2) * (1 - q ^ (N + 1)) =
        (∑ ij ∈ antidiagonal N, g q y ij.1 ij.2) * (1 - y * q ^ (N + 1)) := by
      have e1 : ∀ ij ∈ antidiagonal (N + 1), g q y ij.1 ij.2 * (1 - q ^ (N + 1)) =
          g q y ij.1 ij.2 * (1 - q ^ ij.2) +
            g q y ij.1 ij.2 * (q ^ ij.2 * (1 - q ^ ij.1)) := by
        intro ij hij
        rw [← mem_antidiagonal.mp hij, pow_add]; ring
      rw [Finset.sum_mul, Finset.sum_congr rfl e1, Finset.sum_add_distrib,
        Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ]
      simp only [pow_zero, sub_self, mul_zero, zero_add]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ij hij => ?_
      have hN := mem_antidiagonal.mp hij
      have hp1 := (P_pos hq0 hq1 ij.1).ne'
      have hp2 := (P_pos hq0 hq1 ij.2).ne'
      have h5 : (1 - q ^ (ij.1 + 1)) ≠ 0 :=
        (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero _))).ne'
      have h6 : (1 - q ^ (ij.2 + 1)) ≠ 0 :=
        (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero _))).ne'
      simp only [g, P_succ, T_succ]
      rw [← hN]
      field_simp
      ring
    calc (∑ ij ∈ antidiagonal (N + 1), g q y ij.1 ij.2) * (qPoch q N * (1 - q ^ (N + 1)))
        = (∑ ij ∈ antidiagonal (N + 1), g q y ij.1 ij.2) * (1 - q ^ (N + 1)) * qPoch q N := by
          ring
      _ = _ := by rw [key]; ring

end Aux2507

open Finset OMA.S_arxiv_2507_22011 Aux2507 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2507_22011.main := by
  intro N q hq0 hq1
  have hP := P_pos hq0 hq1
  have hG : ∀ y : ℝ, ∑ b ∈ range (N + 1), g q y b (N - b) =
      (∏ r ∈ range N, (1 - y * q ^ (r + 1))) / qPoch q N := by
    intro y
    rw [eq_div_iff (hP N).ne', ← qb hq0 hq1 y N,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun b j => g q y b j)]
  have hterm : ∀ a b : ℕ, (-1 : ℝ) ^ (a + b) * q ^ ((((a : ℤ) - b) ^ 2 + a + b) / 2) /
        (qPoch q (N - a) * qPoch q a * qPoch q (N - b) * qPoch q b) =
      ((-1) ^ a * q ^ T a / (qPoch q (N - a) * qPoch q a)) * g q ((q ^ a)⁻¹) b (N - b) := by
    intro a b
    have he : (((a : ℤ) - b) ^ 2 + a + b) / 2 = (T a : ℤ) + T b - a * b := by
      have h1 : ((2 * T a : ℕ) : ℤ) = ((a * (a + 1) : ℕ) : ℤ) := by rw [two_T]
      have h2 : ((2 * T b : ℕ) : ℤ) = ((b * (b + 1) : ℕ) : ℤ) := by rw [two_T]
      push_cast at h1 h2
      have h3 : ((a : ℤ) - b) ^ 2 + a + b = 2 * ((T a : ℤ) + T b - a * b) := by
        linear_combination (-1 : ℤ) * h1 + (-1 : ℤ) * h2
      rw [h3]
      exact Int.mul_ediv_cancel_left _ (by norm_num)
    rw [he, zpow_sub₀ hq0.ne', zpow_add₀ hq0.ne', zpow_natCast, zpow_natCast, ← Nat.cast_mul,
      zpow_natCast]
    unfold g
    rw [inv_pow, ← pow_mul, pow_add]
    have h1 := (hP (N - a)).ne'
    have h2 := (hP a).ne'
    have h3 := (hP (N - b)).ne'
    have h4 := (hP b).ne'
    have h5 := (pow_pos hq0 (a * b)).ne'
    field_simp
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b]
  simp_rw [← Finset.mul_sum, hG]
  rw [Finset.sum_eq_single 0]
  · have h0 : ∏ r ∈ range N, (1 - (q ^ 0)⁻¹ * q ^ (r + 1)) = qPoch q N := by simp [qPoch]
    have hT0 : T 0 = 0 := rfl
    have hP0 : qPoch q 0 = 1 := by simp [qPoch]
    have hN := (hP N).ne'
    rw [h0, hT0, hP0, Nat.sub_zero]
    field_simp
  · intro a ha ha0
    have hz : ∏ r ∈ range N, (1 - (q ^ a)⁻¹ * q ^ (r + 1)) = 0 := by
      refine Finset.prod_eq_zero (i := a - 1) (mem_range.mpr ?_) ?_
      · have := mem_range.mp ha; omega
      · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero ha0), inv_mul_cancel₀ (pow_pos hq0 a).ne',
          sub_self]
    rw [hz, zero_div, mul_zero]
  · intro h; exact absurd (mem_range.mpr (Nat.succ_pos N)) h
