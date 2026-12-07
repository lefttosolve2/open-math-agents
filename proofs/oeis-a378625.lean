import OMAStatements.S_oeis_a378625
import Mathlib

namespace PiDigitProof

open OMA.S_oeis_a378625 Finset

private noncomputable def P (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range N, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)

private def Pq : ℕ → ℚ → ℚ
  | 0, _ => 0
  | n + 1, x => Pq n x + (-1 : ℚ) ^ n * x ^ (2 * n + 1) / (2 * n + 1)

private lemma P_eq (N : ℕ) (x : ℚ) : P N (x : ℝ) = (Pq N x : ℝ) := by
  induction N with
  | zero => simp [P, Pq]
  | succ n ih => simp [P, Pq, sum_range_succ, ← ih]

private lemma hasDerivAt_P (N : ℕ) (t : ℝ) : HasDerivAt (P N) (∑ k ∈ range N, (-t ^ 2) ^ k) t := by
  have h := HasDerivAt.fun_sum (u := range N)
    (A := fun k (u : ℝ) => (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
    (A' := fun k => (-1 : ℝ) ^ k * (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k)) / ((2 * k + 1 : ℕ) : ℝ))
    fun k _ => ((hasDerivAt_pow (2 * k + 1) t).const_mul ((-1 : ℝ) ^ k)).div_const _
  exact h.congr_deriv <| sum_congr rfl fun k _ => by
    have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hne, neg_eq_neg_one_mul (t ^ 2), mul_pow, ← pow_mul]

private lemma arctan_ge_even (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : P (2 * m) x ≤ Real.arctan x := by
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt (fun u => Real.arctan u - P (2 * m) u)
      (t ^ (4 * m) / (1 + t ^ 2)) t := fun t _ =>
    ((Real.hasDerivAt_arctan t).sub (hasDerivAt_P (2 * m) t)).congr_deriv <| by
      have hgs := geom_sum_mul (-t ^ 2) (2 * m)
      have hden : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
      rw [show (-t ^ 2) ^ (2 * m) = t ^ (4 * m) by
        rw [neg_eq_neg_one_mul, mul_pow, Even.neg_one_pow ⟨m, by ring⟩, one_mul, ← pow_mul,
          show 2 * (2 * m) = 4 * m by ring]] at hgs
      refine mul_right_cancel₀ hden ?_
      rw [sub_mul, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]
      linear_combination hgs
  have hmono : MonotoneOn (fun t => Real.arctan t - P (2 * m) t) (Set.Icc 0 x) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => by rw [interior_Icc] at ht; exact (hd t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => by rw [interior_Icc] at ht; have := ht.1; positivity)
  have h0 : P (2 * m) 0 = 0 := by simp [P]
  have h := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  dsimp only at h; rw [Real.arctan_zero, h0, sub_self] at h; linarith

private lemma arctan_le_odd (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ P (2 * m + 1) x := by
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt (fun u => P (2 * m + 1) u - Real.arctan u)
      (t ^ (4 * m + 2) / (1 + t ^ 2)) t := fun t _ =>
    ((hasDerivAt_P (2 * m + 1) t).sub (Real.hasDerivAt_arctan t)).congr_deriv <| by
      have hgs := geom_sum_mul (-t ^ 2) (2 * m + 1)
      have hden : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
      rw [show (-t ^ 2) ^ (2 * m + 1) = -(t ^ (4 * m + 2)) by
        rw [neg_eq_neg_one_mul, mul_pow, Odd.neg_one_pow ⟨m, by ring⟩, ← pow_mul,
          show 2 * (2 * m + 1) = 4 * m + 2 by ring]; ring] at hgs
      refine mul_right_cancel₀ hden ?_
      rw [sub_mul, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]
      linear_combination -hgs
  have hmono : MonotoneOn (fun t => P (2 * m + 1) t - Real.arctan t) (Set.Icc 0 x) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => by rw [interior_Icc] at ht; exact (hd t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt)
      (fun t ht => by rw [interior_Icc] at ht; have := ht.1; positivity)
  have h0 : P (2 * m + 1) 0 = 0 := by simp [P]
  have h := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  dsimp only at h; rw [Real.arctan_zero, h0, sub_self] at h; linarith

private lemma machin : Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
  have ha : Real.arctan (1 / 5) ≤ 1 / 5 := by simpa [P] using arctan_le_odd 0 (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have ha0 : 0 ≤ Real.arctan (1 / 5) := by simpa [P] using arctan_ge_even 0 (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have hb : Real.arctan (1 / 239) ≤ 1 / 239 := by simpa [P] using arctan_le_odd 0 (by norm_num : (0 : ℝ) ≤ 1 / 239)
  have hb0 : 0 ≤ Real.arctan (1 / 239) := by simpa [P] using arctan_ge_even 0 (by norm_num : (0 : ℝ) ≤ 1 / 239)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hc : ∀ u : ℝ, |u| < 1 → Real.cos u ≠ 0 := fun u hu =>
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.1 hu], by linarith [abs_lt.1 hu]⟩).ne'
  have hta : ∀ {u v : ℝ}, Real.cos u ≠ 0 → Real.cos v ≠ 0 → Real.cos (u + v) ≠ 0 →
      Real.tan (u + v) = (Real.tan u + Real.tan v) / (1 - Real.tan u * Real.tan v) := fun hu hv huv => by
    simp only [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add] at huv ⊢
    field_simp
  have ht1 : Real.tan (Real.arctan (1 / 5)) = 1 / 5 := Real.tan_arctan _
  have ht2 : Real.tan (2 * Real.arctan (1 / 5)) = 5 / 12 := by
    rw [two_mul, hta (hc _ (by rw [abs_of_nonneg ha0]; linarith)) (hc _ (by rw [abs_of_nonneg ha0]; linarith))
      (hc _ (by rw [abs_of_nonneg (by linarith)]; linarith)), ht1]; norm_num
  have ht4 : Real.tan (4 * Real.arctan (1 / 5)) = 120 / 119 := by
    rw [show 4 * Real.arctan (1 / 5) = 2 * Real.arctan (1 / 5) + 2 * Real.arctan (1 / 5) by ring,
      hta (hc _ (by rw [abs_of_nonneg (by linarith)]; linarith)) (hc _ (by rw [abs_of_nonneg (by linarith)]; linarith))
      (hc _ (by rw [abs_of_nonneg (by linarith)]; linarith)), ht2]; norm_num
  have ht : Real.tan (4 * Real.arctan (1 / 5) - Real.arctan (1 / 239)) = Real.tan (Real.pi / 4) := by
    rw [sub_eq_add_neg, hta (hc _ (by rw [abs_of_nonneg (by linarith)]; linarith))
      (by rw [Real.cos_neg]; exact hc _ (by rw [abs_of_nonneg hb0]; linarith))
      (hc _ (by rw [abs_lt]; constructor <;> linarith)),
      Real.tan_neg, ht4, Real.tan_arctan, Real.tan_pi_div_four]; norm_num
  have heq := Real.strictMonoOn_tan.injOn (by constructor <;> linarith) (by constructor <;> linarith) ht
  linarith

theorem digit32 : piDigit 32 = 0 := by
  have h1 := arctan_ge_even 12 (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have h2 := arctan_le_odd 12 (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have h3 := arctan_ge_even 4 (by norm_num : (0 : ℝ) ≤ 1 / 239)
  have h4 := arctan_le_odd 3 (by norm_num : (0 : ℝ) ≤ 1 / 239)
  have hloq : (314159265358979323846264338327950 : ℚ) ≤ 10 ^ 32 * (16 * Pq 24 (1 / 5) - 4 * Pq 7 (1 / 239)) := by norm_num [Pq]
  have hhiq : (10 : ℚ) ^ 32 * (16 * Pq 25 (1 / 5) - 4 * Pq 8 (1 / 239)) < 314159265358979323846264338327951 := by norm_num [Pq]
  have hlo : (314159265358979323846264338327950 : ℝ) ≤ (10 : ℝ) ^ 32 * Real.pi := by
    have hq : (314159265358979323846264338327950 : ℝ) ≤ (10 : ℝ) ^ 32 * (16 * (Pq 24 (1 / 5) : ℝ) - 4 * (Pq 7 (1 / 239) : ℝ)) := by
      exact_mod_cast hloq
    rw [← P_eq, ← P_eq] at hq; push_cast at hq; rw [machin]; linarith
  have hhi : (10 : ℝ) ^ 32 * Real.pi < (314159265358979323846264338327951 : ℝ) := by
    have hq : (10 : ℝ) ^ 32 * (16 * (Pq 25 (1 / 5) : ℝ) - 4 * (Pq 8 (1 / 239) : ℝ)) < 314159265358979323846264338327951 := by
      exact_mod_cast hhiq
    rw [← P_eq, ← P_eq] at hq; push_cast at hq; rw [machin]; linarith
  have hfl : Nat.floor ((10 : ℝ) ^ 32 * Real.pi) = 314159265358979323846264338327950 := by
    rw [Nat.floor_eq_iff (by positivity)]; exact ⟨by norm_num; linarith, by norm_num; linarith⟩
  unfold piDigit; rw [hfl]

end PiDigitProof

theorem OMA.solution : type_of% @OMA.S_oeis_a378625.main := fun n _ =>
  ⟨32, 1, by norm_num, by norm_num, by simp [OMA.S_oeis_a378625.piBlock, PiDigitProof.digit32]⟩
