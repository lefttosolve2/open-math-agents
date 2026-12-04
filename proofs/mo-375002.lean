import OMAStatements.S_mo_375002
import Mathlib

-- Disproof: on [12.99, 13) we have pi(x) = 5 and li(x) < 7.4044 < 5 + 2.417 <= 5 + sqrt(x) log(x)^3 / (8 pi),
-- so F_3 > 0 there; if F_3 > 0 on [13, oo) then 12.99 is also a threshold and 13 is not the least one.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_375002
open OMA.S_mo_375002 Real

/-- The terms of the series defining `li`, as a function of `u = log x`. -/
noncomputable def t (u : ℝ) (k : ℕ) : ℝ :=
  u ^ (k + 1) / (((k : ℝ) + 1) * ((k + 1).factorial : ℝ))

lemma t_nonneg {u : ℝ} (hu : 0 ≤ u) (k : ℕ) : 0 ≤ t u k := by
  unfold t; positivity

lemma t_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (k : ℕ) : t u k ≤ t v k := by
  unfold t; gcongr

lemma t_summable {u : ℝ} (hu : 0 ≤ u) : Summable (t u) := by
  have h : Summable (fun n : ℕ => u ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial u)
  refine Summable.of_nonneg_of_le (fun k => t_nonneg hu k) (fun k => ?_) h
  unfold t
  apply div_le_div_of_nonneg_left (pow_nonneg hu _) (by positivity)
  have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
  have h2 : (0 : ℝ) ≤ ((k + 1).factorial : ℝ) := by positivity
  nlinarith

lemma t_step {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 3) (m : ℕ) (hm : 3 ≤ m) :
    t u (m + 1) ≤ t u m / 2 := by
  have key : t u (m + 1) = t u m * (u * ((m : ℝ) + 1) / (((m : ℝ) + 2) ^ 2)) := by
    unfold t
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [key]
  have hm' : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hf : u * ((m : ℝ) + 1) / (((m : ℝ) + 2) ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have := t_nonneg hu0 m
  nlinarith

lemma t_geom {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 3) (k : ℕ) :
    t u (k + 16) ≤ t u 16 * (1 / 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := t_step hu0 hu (k + 16) (by omega)
    rw [show k + 1 + 16 = k + 16 + 1 by omega, pow_succ]
    linarith

lemma t_tail {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 3) :
    ∑' k, t u (k + 16) ≤ 2 * t u 16 := by
  have hs : Summable (fun k => t u (k + 16)) := (summable_nat_add_iff 16).mpr (t_summable hu0)
  have hg : Summable (fun k : ℕ => t u 16 * (1 / 2 : ℝ) ^ k) := summable_geometric_two.mul_left _
  calc ∑' k, t u (k + 16) ≤ ∑' k : ℕ, t u 16 * (1 / 2 : ℝ) ^ k :=
        Summable.tsum_le_tsum (fun k => t_geom hu0 hu k) hs hg
    _ = 2 * t u 16 := by rw [tsum_mul_left, tsum_geometric_two]; ring

lemma S_upper {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 2.56495) : ∑' k, t u k ≤ 5.8774 := by
  rw [← (t_summable hu0).sum_add_tsum_nat_add 16]
  have h1 : ∑ k ∈ Finset.range 16, t u k ≤ ∑ k ∈ Finset.range 16, t 2.56495 k :=
    Finset.sum_le_sum fun k _ => t_mono hu0 hu k
  have h2 : ∑' k, t u (k + 16) ≤ 2 * t u 16 := t_tail hu0 (by linarith)
  have h3 : t u 16 ≤ t 2.56495 16 := t_mono hu0 hu 16
  have h4 : ∑ k ∈ Finset.range 16, t 2.56495 k + 2 * t 2.56495 16 ≤ 5.8774 := by
    norm_num [t, Finset.sum_range_succ, Nat.factorial]
  linarith

lemma S_lower {u : ℝ} (hu0 : 0 ≤ u) : u + u ^ 2 / 4 + u ^ 3 / 18 ≤ ∑' k, t u k := by
  have h := (t_summable hu0).sum_le_tsum (Finset.range 3) (fun i _ => t_nonneg hu0 i)
  have e : ∑ k ∈ Finset.range 3, t u k = u + u ^ 2 / 4 + u ^ 3 / 18 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, t]
    norm_num [Nat.factorial]
  linarith

lemma log13_upper : Real.log 13 < 2.56495 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (3 : ℝ) / 16) (by norm_num [abs_of_pos]) 12
  have e : Real.log 13 = 4 * Real.log 2 + Real.log (1 - 3 / 16) := by
    rw [show (1 : ℝ) - 3 / 16 = 13 / 16 by norm_num, Real.log_div (by norm_num) (by norm_num),
      show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    push_cast; ring
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ] at h e
  have := Real.log_two_lt_d9
  linarith [h.2]

lemma log1299_lower : (2.56417 : ℝ) < Real.log 12.99 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (3.01 : ℝ) / 16) (by norm_num [abs_of_pos]) 12
  have e : Real.log 12.99 = 4 * Real.log 2 + Real.log (1 - 3.01 / 16) := by
    rw [show (1 : ℝ) - 3.01 / 16 = 12.99 / 16 by norm_num, Real.log_div (by norm_num) (by norm_num),
      show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    push_cast; ring
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ] at h e
  have := Real.log_two_gt_d9
  linarith [h.1]

lemma loglog_upper : Real.log 2.56495 < 0.94194 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (-0.282475 : ℝ)) (by norm_num [abs_of_neg]) 14
  have e : Real.log 2.56495 = Real.log 2 + Real.log (1 - (-0.282475)) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ] at h e
  have := Real.log_two_lt_d9
  linarith [h.2]

lemma gamma_upper : eulerMascheroniConstant < 0.58502 := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 64
  have hH : (harmonic 64 : ℝ) < 4.7439 := by
    have h1 : harmonic 64 < (47439 / 10000 : ℚ) := by norm_num [harmonic, Finset.sum_range_succ]
    have h2 : ((harmonic 64 : ℚ) : ℝ) < ((47439 / 10000 : ℚ) : ℝ) := Rat.cast_lt.mpr h1
    push_cast at h2
    linarith
  have hl : Real.log (64 : ℕ) = 6 * Real.log 2 := by
    rw [show ((64 : ℕ) : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; push_cast; ring
  have := Real.log_two_gt_d9
  simp only [Real.eulerMascheroniSeq', show (64 : ℕ) ≠ 0 by norm_num, if_false] at h
  rw [hl] at h
  linarith

lemma F3_pos {x : ℝ} (hx : 12.99 ≤ x) (hx13 : x < 13) : 0 < F 3 x := by
  have hx0 : 0 < x := by linarith
  have hu_lo : 2.56417 ≤ Real.log x :=
    le_trans log1299_lower.le (Real.log_le_log (by norm_num) hx)
  have hu_hi : Real.log x ≤ 2.56495 := le_trans (Real.log_le_log hx0 hx13.le) log13_upper.le
  have hfl : ⌊x⌋₊ = 12 := by
    rw [Nat.floor_eq_iff hx0.le]
    constructor <;> push_cast <;> linarith
  have hpc : Nat.primeCounting 12 = 5 := by decide
  have hli : li x = eulerMascheroniConstant + Real.log (Real.log x) + ∑' k, t (Real.log x) k := rfl
  have hu0 : (0 : ℝ) ≤ Real.log x := by linarith
  have hS_hi := S_upper hu0 hu_hi
  have hS_lo := S_lower hu0
  have hll : Real.log (Real.log x) ≤ 0.94194 :=
    ((Real.log_le_log (by linarith) hu_hi).trans loglog_upper.le)
  have hll0 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by linarith)
  have hγ := gamma_upper
  have hγ0 := Real.one_half_lt_eulerMascheroniConstant
  have hsq2 : (2.56417 : ℝ) ^ 2 ≤ Real.log x ^ 2 := pow_le_pow_left₀ (by norm_num) hu_lo 2
  have hsq3 : (2.56417 : ℝ) ^ 3 ≤ Real.log x ^ 3 := pow_le_pow_left₀ (by norm_num) hu_lo 3
  have hli_lo : 5 ≤ li x := by rw [hli]; nlinarith
  have hli_hi : li x < 7.4045 := by rw [hli]; linarith
  have hsqrt : (3.604 : ℝ) ≤ Real.sqrt x := by
    rw [show (3.604 : ℝ) = Real.sqrt (3.604 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hprod : (3.604 : ℝ) * 2.56417 ^ 3 ≤ Real.sqrt x * Real.log x ^ 3 :=
    mul_le_mul hsqrt hsq3 (by norm_num) (Real.sqrt_nonneg _)
  have hpi := Real.pi_lt_d4
  have hg : 2.417 ≤ Real.sqrt x * Real.log x ^ 3 / (8 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  unfold F
  rw [hfl, hpc, abs_of_nonpos (by push_cast; linarith)]
  push_cast
  linarith

end OMA.P_mo_375002

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375002.main) := by
  rintro ⟨⟨_, h13⟩, hlb⟩
  have hmem : (12.99 : ℝ) ∈ {a : ℝ | 1 < a ∧ ∀ x : ℝ, a ≤ x → 0 < OMA.S_mo_375002.F 3 x} := by
    refine ⟨by norm_num, fun x hx => ?_⟩
    rcases lt_or_ge x 13 with h | h
    · exact OMA.P_mo_375002.F3_pos hx h
    · exact h13 x h
  have h := hlb hmem
  norm_num at h
