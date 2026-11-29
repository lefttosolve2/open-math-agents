import OMAStatements.S_oeis_a092687
import Mathlib

/-!
# Proof of the nth-root growth conjecture for OEIS A092687

Source: OEIS A092687, https://oeis.org/A092687.

Proof outline:
1. Introduce the weighted binomial sum V(r, n) and prove the recurrence
   V(r, n + 2) = 2 * V(r, n + 1) + r * V(r, n) and its Binet closed form.
2. At r = 3, V(3, n) <= 3^n yields the upper bound a(n) <= 3^n by strong induction.
3. For r in [1, 3), V(r, n) >= (1/2) * (1 + sqrt(1 + r))^n bootstraps lower bounds
   C_m * r_m^n <= a(n) with r_m -> 3, giving a(n)^(1/n) -> 3.
-/

namespace OMA.A092687Proof

open Finset Filter
open scoped Topology

private def term (r : ℝ) (m k : ℕ) : ℝ :=
  ((m - k).choose k : ℝ) * (2 : ℝ) ^ (m - 2 * k) * r ^ k

private def V (r : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n / 2 + 1), term r n k

private lemma term_eq_zero_of_gt (r : ℝ) {m k : ℕ} (h : m / 2 < k) : term r m k = 0 := by
  unfold term
  have hlt : m - k < k := by omega
  simp [Nat.choose_eq_zero_of_lt hlt]

private lemma V_eq_sum_range (r : ℝ) {m M : ℕ} (hM : m / 2 + 1 ≤ M) :
    V r m = ∑ k ∈ range M, term r m k := by
  unfold V
  refine sum_subset (range_mono hM) ?_
  intro k _ hk
  apply term_eq_zero_of_gt
  simp only [mem_range] at hk
  omega

private lemma V_zero (r : ℝ) : V r 0 = 1 := by
  simp [V, term]

private lemma V_one (r : ℝ) : V r 1 = 2 := by
  simp [V, term]

private lemma term_step (r : ℝ) {n k : ℕ} (hk : 2 * k ≤ n) :
    term r (n + 2) (k + 1) = 2 * term r (n + 1) (k + 1) + r * term r n k := by
  unfold term
  have hsub1 : n + 2 - (k + 1) = (n - k) + 1 := by omega
  have hsub2 : n + 2 - 2 * (k + 1) = n - 2 * k := by omega
  have hsub3 : n + 1 - (k + 1) = n - k := by omega
  rw [hsub1, hsub2, hsub3, Nat.choose_succ_succ, Nat.cast_add]
  by_cases hlt : 2 * k < n
  · have hpow : n - 2 * k = (n + 1 - 2 * (k + 1)) + 1 := by omega
    rw [hpow, pow_succ, pow_succ]
    ring
  · have heq : n - k < k + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt heq]
    simp only [Nat.cast_zero, zero_mul, add_zero, mul_zero, zero_add]
    rw [pow_succ]
    ring

private lemma V_add_two (r : ℝ) (n : ℕ) :
    V r (n + 2) = 2 * V r (n + 1) + r * V r n := by
  have h1 : V r (n + 2) = ∑ k ∈ range (n / 2 + 2), term r (n + 2) k :=
    V_eq_sum_range r (by omega)
  have h2 : V r (n + 1) = ∑ k ∈ range (n / 2 + 2), term r (n + 1) k :=
    V_eq_sum_range r (by omega)
  rw [h1, h2, V]
  rw [sum_range_succ' (fun k => term r (n + 2) k), sum_range_succ' (fun k => term r (n + 1) k)]
  have h0 : term r (n + 2) 0 = 2 * term r (n + 1) 0 := by
    simp [term, pow_succ]
    ring
  have hsum :
      ∑ k ∈ range (n / 2 + 1), term r (n + 2) (k + 1) =
        2 * (∑ k ∈ range (n / 2 + 1), term r (n + 1) (k + 1)) +
          r * (∑ k ∈ range (n / 2 + 1), term r n k) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro k hk
    simp only [mem_range] at hk
    exact term_step r (by omega)
  linarith

private lemma V_closed_form {r : ℝ} (hr : 0 < r) (n : ℕ) :
    let s := 1 + Real.sqrt (1 + r)
    let t := 1 - Real.sqrt (1 + r)
    V r n = (s ^ (n + 1) - t ^ (n + 1)) / (s - t) := by
  intro s t
  have hpos : 0 < 1 + r := by linarith
  have hsq : Real.sqrt (1 + r) ^ 2 = 1 + r := Real.sq_sqrt hpos.le
  have hsqrt_pos : 0 < Real.sqrt (1 + r) := Real.sqrt_pos.mpr hpos
  have hst : s - t = 2 * Real.sqrt (1 + r) := by dsimp [s, t]; ring
  have hst_ne : s - t ≠ 0 := by rw [hst]; positivity
  have hs2 : s ^ 2 = 2 * s + r := by dsimp [s]; nlinarith
  have ht2 : t ^ 2 = 2 * t + r := by dsimp [t]; nlinarith
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      rw [V_zero, pow_one, pow_one, div_self hst_ne]
    | 1 =>
      rw [V_one]
      have hst_sum : s + t = 2 := by dsimp [s, t]; ring
      rw [show (1 + 1 : ℕ) = 2 from rfl]
      field_simp [hst_ne]
      nlinarith
    | m + 2 =>
      rw [V_add_two, ih (m + 1) (by omega), ih m (by omega)]
      field_simp [hst_ne]
      have h1 : s ^ (m + 2 + 1) = s ^ (m + 1) * s ^ 2 := by ring
      have h2 : t ^ (m + 2 + 1) = t ^ (m + 1) * t ^ 2 := by ring
      rw [h1, h2, hs2, ht2]
      ring

private lemma V_three_le (n : ℕ) : V 3 n ≤ (3 : ℝ) ^ n := by
  have hcf := V_closed_form (r := 3) (by norm_num) n
  have hsqrt : Real.sqrt (1 + 3 : ℝ) = 2 := by
    rw [show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [hsqrt] at hcf
  rw [hcf]
  have hpow : (-1 : ℝ) ≤ (1 - 2 : ℝ) ^ (n + 1) := by
    rw [show (1 - 2 : ℝ) = -1 by norm_num]
    rcases neg_one_pow_eq_or ℝ (n + 1) with h | h <;> linarith
  have h3pos : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  norm_num at hpow ⊢
  rw [show (3 : ℝ) ^ (n + 1) = 3 * (3 : ℝ) ^ n by rw [pow_succ]; ring]
  linarith

private lemma V_lower {r : ℝ} (hr1 : 1 ≤ r) (hr3 : r < 3) (n : ℕ) :
    (1 / 2 : ℝ) * (1 + Real.sqrt (1 + r)) ^ n ≤ V r n := by
  have hcf := V_closed_form (r := r) (by linarith) n
  set u := Real.sqrt (1 + r)
  set s := 1 + u
  set t := 1 - u
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hu_gt1 : 1 < u := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + r) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hu_lt2 : u < 2 := by
    have : Real.sqrt (1 + r) < Real.sqrt (2 ^ 2) :=
      Real.sqrt_lt_sqrt (by linarith) (by linarith)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have ht_abs : |t| ≤ 1 := by
    rw [abs_le]
    constructor <;> dsimp [t] <;> linarith
  have ht_pow : t ^ (n + 1) ≤ 1 := by
    calc t ^ (n + 1) ≤ |t ^ (n + 1)| := le_abs_self _
      _ = |t| ^ (n + 1) := abs_pow t (n + 1)
      _ ≤ 1 ^ (n + 1) := pow_le_pow_left₀ (abs_nonneg t) ht_abs (n + 1)
      _ = 1 := one_pow _
  have hs_pow : 1 ≤ s ^ n := one_le_pow₀ (by dsimp [s]; linarith)
  have hst : s - t = 2 * u := by dsimp [s, t]; ring
  rw [hcf, hst]
  rw [le_div_iff₀ (by positivity)]
  have hnum : u * s ^ n ≤ s ^ (n + 1) - t ^ (n + 1) := by
    have hs1 : s ^ (n + 1) - s ^ n = u * s ^ n := by
      rw [pow_succ]
      dsimp [s]
      ring
    linarith
  linarith

private noncomputable def rSeq : ℕ → ℝ
  | 0 => 1
  | m + 1 => 1 + Real.sqrt (1 + rSeq m)

private lemma rSeq_bounds (m : ℕ) : 1 ≤ rSeq m ∧ rSeq m < 3 := by
  induction m with
  | zero =>
    simp [rSeq]
  | succ m ih =>
    rcases ih with ⟨h1, h3⟩
    simp only [rSeq]
    constructor
    · linarith [Real.sqrt_nonneg (1 + rSeq m)]
    · have : Real.sqrt (1 + rSeq m) < Real.sqrt (2 ^ 2) :=
        Real.sqrt_lt_sqrt (by linarith) (by linarith)
      rw [Real.sqrt_sq (by norm_num)] at this
      linarith

private lemma rSeq_gap (m : ℕ) : 3 - rSeq m ≤ 2 * (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero =>
    simp [rSeq]
    norm_num
  | succ m ih =>
    have ⟨h1, _⟩ := rSeq_bounds m
    simp only [rSeq]
    set u := Real.sqrt (1 + rSeq m)
    have hu_sq : u ^ 2 = 1 + rSeq m := Real.sq_sqrt (by linarith)
    have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
    have hprod : (2 - u) * (2 + u) = 3 - rSeq m := by nlinarith
    have hle : 2 * (2 - u) ≤ (2 - u) * (2 + u) := by
      have h2u : 0 ≤ 2 - u := by
        have := (rSeq_bounds (m + 1)).2
        simp only [rSeq] at this
        linarith
      nlinarith
    rw [pow_succ]
    linarith

private lemma a_eq_sum_cast {a : ℕ → ℕ}
    (ha : ∀ n : ℕ, 0 < n →
      a n = ∑ k ∈ range (n / 2 + 1), (n - k).choose k * 2 ^ (n - 2 * k) * a k)
    {n : ℕ} (hn : 0 < n) :
    (a n : ℝ) = ∑ k ∈ range (n / 2 + 1),
      ((n - k).choose k : ℝ) * (2 : ℝ) ^ (n - 2 * k) * (a k : ℝ) := by
  rw [ha n hn]
  push_cast
  rfl

private lemma a_upper {a : ℕ → ℕ} (ha0 : a 0 = 1)
    (ha : ∀ n : ℕ, 0 < n →
      a n = ∑ k ∈ range (n / 2 + 1), (n - k).choose k * 2 ^ (n - 2 * k) * a k)
    (n : ℕ) : (a n : ℝ) ≤ (3 : ℝ) ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ha0]
    · rw [a_eq_sum_cast ha hn]
      have hle : ∑ k ∈ range (n / 2 + 1),
          ((n - k).choose k : ℝ) * (2 : ℝ) ^ (n - 2 * k) * (a k : ℝ) ≤ V 3 n := by
        unfold V term
        refine sum_le_sum ?_
        intro k hk
        simp only [mem_range] at hk
        have hkn : k < n := by omega
        exact mul_le_mul_of_nonneg_left (ih k hkn) (by positivity)
      exact hle.trans (V_three_le n)

private lemma a_ge_one {a : ℕ → ℕ} (ha0 : a 0 = 1)
    (ha : ∀ n : ℕ, 0 < n →
      a n = ∑ k ∈ range (n / 2 + 1), (n - k).choose k * 2 ^ (n - 2 * k) * a k)
    (n : ℕ) : (1 : ℝ) ≤ (a n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ha0]
  · rw [a_eq_sum_cast ha hn]
    have h0 : 0 ∈ range (n / 2 + 1) := by simp
    have hle := single_le_sum (f := fun k => ((n - k).choose k : ℝ) * (2 : ℝ) ^ (n - 2 * k) * (a k : ℝ))
      (fun k _ => by positivity) h0
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_zero, one_mul, ha0, mul_one] at hle
    exact (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hle

private lemma a_lower {a : ℕ → ℕ} (ha0 : a 0 = 1)
    (ha : ∀ n : ℕ, 0 < n →
      a n = ∑ k ∈ range (n / 2 + 1), (n - k).choose k * 2 ^ (n - 2 * k) * a k)
    (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, C * (rSeq m) ^ n ≤ (a n : ℝ) := by
  induction m with
  | zero =>
    refine ⟨1, by norm_num, fun n => ?_⟩
    simp only [rSeq, one_pow, mul_one]
    exact a_ge_one ha0 ha n
  | succ m ih =>
    rcases ih with ⟨C, hC, hbound⟩
    refine ⟨min 1 (C / 2), lt_min (by norm_num) (by linarith), fun n => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [pow_zero, mul_one, ha0, Nat.cast_one]
      exact min_le_left _ _
    · have hsum : C * V (rSeq m) n ≤ (a n : ℝ) := by
        rw [a_eq_sum_cast ha hn, V, mul_sum]
        refine sum_le_sum ?_
        intro k _
        unfold term
        have hk := hbound k
        calc C * (((n - k).choose k : ℝ) * (2 : ℝ) ^ (n - 2 * k) * (rSeq m) ^ k)
            = ((n - k).choose k : ℝ) * (2 : ℝ) ^ (n - 2 * k) * (C * (rSeq m) ^ k) := by ring
          _ ≤ ((n - k).choose k : ℝ) * (2 : ℝ) ^ (n - 2 * k) * (a k : ℝ) :=
              mul_le_mul_of_nonneg_left hk (by positivity)
      have ⟨hr1, hr3⟩ := rSeq_bounds m
      have hV := V_lower hr1 hr3 n
      have hr_nonneg : 0 ≤ (rSeq (m + 1)) ^ n := by
        have := (rSeq_bounds (m + 1)).1
        positivity
      calc min 1 (C / 2) * (rSeq (m + 1)) ^ n
          ≤ (C / 2) * (rSeq (m + 1)) ^ n :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hr_nonneg
        _ = C * ((1 / 2 : ℝ) * (1 + Real.sqrt (1 + rSeq m)) ^ n) := by simp [rSeq]; ring
        _ ≤ C * V (rSeq m) n := mul_le_mul_of_nonneg_left hV hC.le
        _ ≤ (a n : ℝ) := hsum

private lemma tendsto_const_rpow_inv {C : ℝ} (hC : 0 < C) :
    Tendsto (fun n : ℕ => C ^ ((1 : ℝ) / n)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => Real.log C * ((1 : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa only [mul_zero] using (tendsto_const_nhds (x := Real.log C)).mul h0
  have h2 : Tendsto (fun n : ℕ => Real.exp (Real.log C * ((1 : ℝ) / (n : ℝ)))) atTop (𝓝 1) := by
    have hcomp := Real.continuous_exp.continuousAt.tendsto.comp h1
    rw [Real.exp_zero] at hcomp
    exact hcomp
  refine h2.congr fun n => ?_
  rw [Real.rpow_def_of_pos hC]

theorem main_proof :
    ∀ a : ℕ → ℕ, a 0 = 1 →
      (∀ n : ℕ, 0 < n →
        a n = ∑ k ∈ range (n / 2 + 1), (n - k).choose k * 2 ^ (n - 2 * k) * a k) →
      Tendsto (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 3) := by
  intro a ha0 ha
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 4 by linarith)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hr_close : 3 - ε / 2 < rSeq m := by
    have := rSeq_gap m
    linarith
  obtain ⟨C, hC, hlower⟩ := a_lower ha0 ha m
  have hlim : Tendsto (fun n : ℕ => C ^ ((1 : ℝ) / n) * rSeq m) atTop (𝓝 (rSeq m)) := by
    simpa using (tendsto_const_rpow_inv hC).mul tendsto_const_nhds
  have hev : ∀ᶠ n : ℕ in atTop, 3 - ε < C ^ ((1 : ℝ) / n) * rSeq m :=
    hlim.eventually (Ioi_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by positivity
  have hrm_nonneg : 0 ≤ rSeq m := by linarith [(rSeq_bounds m).1]
  have hupper_rpow : (a n : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤ 3 := by
    calc (a n : ℝ) ^ ((1 : ℝ) / (n : ℝ))
        ≤ ((3 : ℝ) ^ n) ^ ((1 : ℝ) / (n : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (a_upper ha0 ha n) hinv_nonneg
      _ = ((3 : ℝ) ^ (n : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) := by rw [Real.rpow_natCast]
      _ = (3 : ℝ) ^ ((n : ℝ) * ((1 : ℝ) / (n : ℝ))) := by rw [← Real.rpow_mul (by norm_num)]
      _ = 3 := by rw [mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  have hlower_rpow : C ^ ((1 : ℝ) / (n : ℝ)) * rSeq m ≤ (a n : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
    calc C ^ ((1 : ℝ) / (n : ℝ)) * rSeq m
        = C ^ ((1 : ℝ) / (n : ℝ)) * ((rSeq m) ^ n) ^ ((1 : ℝ) / (n : ℝ)) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hrm_nonneg,
            mul_one_div_cancel hn_pos.ne', Real.rpow_one]
      _ = (C * (rSeq m) ^ n) ^ ((1 : ℝ) / (n : ℝ)) := by
          rw [Real.mul_rpow hC.le (pow_nonneg hrm_nonneg n)]
      _ ≤ (a n : ℝ) ^ ((1 : ℝ) / (n : ℝ)) :=
          Real.rpow_le_rpow (by positivity) (hlower n) hinv_nonneg
  have hlt_low : 3 - ε < (a n : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := lt_of_lt_of_le (hN n hnN) hlower_rpow
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.A092687Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a092687.main :=
  OMA.A092687Proof.main_proof
