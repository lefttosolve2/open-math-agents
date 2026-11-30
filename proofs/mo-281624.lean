import OMAStatements.S_mo_281624
import Mathlib

-- Problem: Is the P.M.F. of the first return time of a random walk monotone?
-- Upstream: formal-conjectures statements/mo-281624.lean:0 (declaration OMA.S_mo_281624.main)
-- Credit: @mattk7
-- Disproof: Explicit zero-mean, skip-free downward (X >= -1) i.i.d. random walk of period k = 1
-- on Z whose first-return-time probabilities p_n = Pr[T = n] jump upward infinitely often.

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators

namespace Mo281624Disproof

/-- Rapidly growing jump sizes `M j`. -/
def M : ℕ → ℕ
  | 0 => 10 ^ 9
  | j + 1 => 10 ^ 6 * 2 ^ (8 * (j + 2)) * (M j) ^ 3

/-- Upper bound `B j` on all jumps strictly smaller than `M j`. -/
def B : ℕ → ℕ
  | 0 => 1
  | j + 1 => M j

/-- Tail mean contribution `δ j = 2^{-(j+1)}`. -/
noncomputable def δ (j : ℕ) : ℝ := ((2 : ℝ)⁻¹) ^ (j + 1)

/-- Mean contribution `a j = 2^{-(j+2)}` of jump `M j`. -/
noncomputable def a (j : ℕ) : ℝ := ((2 : ℝ)⁻¹) ^ (j + 2)

/-- Probability `q j = a j / M j` of jump `M j`. -/
noncomputable def q (j : ℕ) : ℝ := a j / (M j : ℝ)

/-- Horizon `L j = 2^{j+2} * M j = 2 * M j / δ j`. -/
def L (j : ℕ) : ℕ := 2 ^ (j + 2) * M j

lemma M_ge_10e9 (j : ℕ) : 10 ^ 9 ≤ M j := by
  induction j with
  | zero => simp [M]
  | succ j ih =>
    have h1 : 1 ≤ 2 ^ (8 * (j + 2)) := Nat.one_le_pow _ _ (by omega)
    have h2 : M j ≤ (M j) ^ 3 := by
      have : 1 ≤ M j := by omega
      calc M j = M j * 1 * 1 := by ring
        _ ≤ M j * M j * M j := by nlinarith
        _ = (M j) ^ 3 := by ring
    dsimp [M]
    nlinarith

lemma M_ge_two (j : ℕ) : 2 ≤ M j := le_trans (by norm_num) (M_ge_10e9 j)

lemma M_pos (j : ℕ) : 0 < M j := lt_of_lt_of_le (by norm_num) (M_ge_two j)

lemma M_pos_real (j : ℕ) : (0 : ℝ) < (M j : ℝ) := Nat.cast_pos.mpr (M_pos j)

lemma M_lt_succ (j : ℕ) : M j < M (j + 1) := by
  dsimp [M]
  have h1 : 1 ≤ 2 ^ (8 * (j + 2)) := Nat.one_le_pow _ _ (by omega)
  have h2 : 10 ^ 9 ≤ M j := M_ge_10e9 j
  have h3 : M j ≤ (M j) ^ 3 := by
    calc M j = M j * 1 * 1 := by ring
      _ ≤ M j * M j * M j := by nlinarith
      _ = (M j) ^ 3 := by ring
  nlinarith

lemma M_strictMono : StrictMono M := strictMono_nat_of_lt_succ M_lt_succ

lemma M_injective : Function.Injective M := M_strictMono.injective

lemma id_le_M (j : ℕ) : j ≤ M j := M_strictMono.id_le j

lemma B_pos (j : ℕ) : 1 ≤ B j := by
  cases j with
  | zero => simp [B]
  | succ k => exact le_trans (by norm_num) (M_ge_two k)

lemma B_pos_real (j : ℕ) : (0 : ℝ) < (B j : ℝ) := Nat.cast_pos.mpr (B_pos j)

lemma M_le_B {i j : ℕ} (hij : i < j) : M i ≤ B j := by
  cases j with
  | zero => omega
  | succ k =>
    simp only [B]
    exact M_strictMono.monotone (by omega)

lemma δ_pos (j : ℕ) : 0 < δ j := by
  unfold δ
  positivity

lemma a_pos (j : ℕ) : 0 < a j := by
  unfold a
  positivity

lemma a_eq_half_δ (j : ℕ) : a j = δ j / 2 := by
  unfold a δ
  rw [pow_succ, div_eq_mul_inv]

lemma q_pos (j : ℕ) : 0 < q j := div_pos (a_pos j) (M_pos_real j)

lemma q_nonneg (j : ℕ) : 0 ≤ q j := (q_pos j).le

lemma q_mul_M (j : ℕ) : q j * (M j : ℝ) = a j :=
  div_mul_cancel₀ (a j) (M_pos_real j).ne'

lemma summable_a : Summable a := by
  have h : Summable (fun j : ℕ => ((2 : ℝ)⁻¹) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 : a = fun j => ((2 : ℝ)⁻¹) ^ 2 * ((2 : ℝ)⁻¹) ^ j := by
    ext j; unfold a; rw [← pow_add, add_comm]
  rw [h2]
  exact h.mul_left _

lemma tsum_a : ∑' j : ℕ, a j = 1 / 2 := by
  have h2 : a = fun j => ((2 : ℝ)⁻¹) ^ 2 * ((2 : ℝ)⁻¹) ^ j := by
    ext j; unfold a; rw [← pow_add, add_comm]
  rw [h2, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma sum_a_range (j : ℕ) : ∑ i ∈ Finset.range j, a i = 1 / 2 - δ j := by
  induction j with
  | zero => simp [δ]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, a_eq_half_δ]
    have hδ : δ (j + 1) = δ j / 2 := by
      unfold δ; rw [pow_succ, div_eq_mul_inv]
    linarith

lemma summable_q : Summable q := by
  refine Summable.of_nonneg_of_le q_nonneg (fun j => ?_) summable_a
  unfold q
  exact div_le_self (a_pos j).le (by exact_mod_cast le_trans (by norm_num) (M_ge_two j))

lemma tsum_q_le_quarter : ∑' j : ℕ, q j ≤ 1 / 4 := by
  have hle : ∀ j, q j ≤ a j / 2 := fun j => by
    unfold q
    exact div_le_div_of_nonneg_left (a_pos j).le (by norm_num) (by exact_mod_cast M_ge_two j)
  have hsum : ∑' j : ℕ, q j ≤ ∑' j : ℕ, (a j / 2) :=
    summable_q.tsum_le_tsum hle (summable_a.div_const 2)
  rw [tsum_div_const, tsum_a] at hsum
  linarith

/-- Probability of step `0`. -/
noncomputable def p0 : ℝ := 1 / 2 - ∑' j : ℕ, q j

lemma p0_ge_quarter : 1 / 4 ≤ p0 := by
  unfold p0; linarith [tsum_q_le_quarter]

lemma p0_pos : 0 < p0 := lt_of_lt_of_le (by norm_num) p0_ge_quarter

lemma L_pos (j : ℕ) : 16 ≤ L j := by
  unfold L
  have h1 : 4 ≤ 2 ^ (j + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := M_ge_10e9 j
  nlinarith

lemma L_mul_δ (j : ℕ) : (L j : ℝ) * δ j = 2 * (M j : ℝ) := by
  unfold L δ
  push_cast
  have h : (2 : ℝ) ^ (j + 2) * ((2 : ℝ)⁻¹) ^ (j + 1) = 2 := by
    rw [pow_succ', mul_assoc, ← mul_pow]
    norm_num
  nlinarith

lemma M_ge_cheb_thresh (j : ℕ) : 400 * (B j : ℝ) ^ 2 / δ j ≤ (M j : ℝ) := by
  have hδ : (δ j)⁻¹ = (2 : ℝ) ^ (j + 1) := by
    unfold δ; rw [inv_pow, inv_inv]
  rw [div_eq_mul_inv, hδ]
  cases j with
  | zero =>
    simp only [B, M]
    norm_num
  | succ k =>
    simp only [B, M]
    have hM : (10 ^ 9 : ℝ) ≤ (M k : ℝ) := by exact_mod_cast M_ge_10e9 k
    have h2 : (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ (8 * (k + 2)) := by
      have : k + 2 ≤ 8 * (k + 2) := by omega
      exact_mod_cast Nat.pow_le_pow_right (by omega) this
    push_cast
    have hM2 : (M k : ℝ) ^ 2 ≤ (M k : ℝ) ^ 3 := by nlinarith
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (8 * (k + 2)) := by positivity
    nlinarith

lemma M_gt_chernoff_thresh (j : ℕ) : 307200 * (B j : ℝ) ^ 3 / (δ j) ^ 8 < (M j : ℝ) := by
  have hδ : ((δ j) ^ 8)⁻¹ = (2 : ℝ) ^ (8 * (j + 1)) := by
    unfold δ
    rw [inv_pow, ← inv_pow, inv_inv, ← pow_mul, mul_comm]
  rw [div_eq_mul_inv, hδ]
  cases j with
  | zero =>
    simp only [B, M]
    norm_num
  | succ k =>
    simp only [B, M]
    push_cast
    have hM3 : (0 : ℝ) < (M k : ℝ) ^ 3 := by
      have := M_pos_real k; positivity
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (8 * (k + 2)) := by positivity
    nlinarith

/-- Step values indexed by `ℕ`: `0 ↦ -1`, `1 ↦ 0`, `j + 2 ↦ M j`. -/
def stepVal : ℕ → ℤ
  | 0 => -1
  | 1 => 0
  | j + 2 => (M j : ℤ)

/-- Step probabilities indexed by `ℕ`. -/
noncomputable def stepProb : ℕ → ℝ
  | 0 => 1 / 2
  | 1 => p0
  | j + 2 => q j

lemma stepVal_strictMono : StrictMono stepVal := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  match n with
  | 0 => simp [stepVal]
  | 1 =>
    simp only [stepVal]
    exact_mod_cast M_pos 0
  | j + 2 =>
    simp only [stepVal]
    exact_mod_cast M_lt_succ j

lemma stepVal_injective : Function.Injective stepVal := stepVal_strictMono.injective

lemma stepVal_ge_neg_one (n : ℕ) : -1 ≤ stepVal n := by
  match n with
  | 0 => simp [stepVal]
  | 1 => simp [stepVal]
  | j + 2 => simp only [stepVal]; omega

lemma stepProb_pos (n : ℕ) : 0 < stepProb n := by
  match n with
  | 0 => simp [stepProb]
  | 1 => exact p0_pos
  | j + 2 => exact q_pos j

lemma stepProb_nonneg (n : ℕ) : 0 ≤ stepProb n := (stepProb_pos n).le

lemma summable_stepProb : Summable stepProb := by
  rw [← summable_nat_add_iff 2]
  exact summable_q

lemma tsum_stepProb : ∑' n : ℕ, stepProb n = 1 := by
  rw [summable_stepProb.tsum_eq_zero_add]
  have h1 : Summable (fun n => stepProb (n + 1)) := (summable_nat_add_iff 1).mpr summable_stepProb
  rw [h1.tsum_eq_zero_add]
  simp only [stepProb, p0]
  ring

/-- Single-step probability measure on `ℤ`. -/
noncomputable def ν : Measure ℤ :=
  Measure.sum (fun n : ℕ => ENNReal.ofReal (stepProb n) • Measure.dirac (stepVal n))

instance isProbabilityMeasure_ν : IsProbabilityMeasure ν := by
  constructor
  rw [ν, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg stepProb_nonneg summable_stepProb, tsum_stepProb,
    ENNReal.ofReal_one]

lemma ν_apply (s : Set ℤ) (hs : MeasurableSet s) :
    ν s = ∑' n : ℕ, ENNReal.ofReal (stepProb n) * s.indicator 1 (stepVal n) := by
  rw [ν, Measure.sum_apply _ hs]
  congr 1; ext n
  rw [Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]

lemma ν_singleton_stepVal (k : ℕ) : ν {stepVal k} = ENNReal.ofReal (stepProb k) := by
  rw [ν_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_single k]
  · simp
  · intro n hn
    have hne : stepVal n ≠ stepVal k := fun h => hn (stepVal_injective h)
    rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne), mul_zero]

lemma ν_zero : ν {0} = ENNReal.ofReal p0 := by
  simpa [stepVal, stepProb] using ν_singleton_stepVal 1

lemma ν_M (j : ℕ) : ν {(M j : ℤ)} = ENNReal.ofReal (q j) := by
  simpa [stepVal, stepProb] using ν_singleton_stepVal (j + 2)

lemma ν_ae_ge_neg_one : ∀ᵐ x ∂ν, (-1 : ℤ) ≤ x := by
  rw [ae_iff]
  rw [ν_apply _ (MeasurableSet.of_discrete)]
  refine ENNReal.tsum_eq_zero.mpr fun n => ?_
  have h : stepVal n ∉ {x : ℤ | ¬ (-1 : ℤ) ≤ x} := by
    simp [stepVal_ge_neg_one n]
  rw [Set.indicator_of_notMem h, mul_zero]

lemma integrable_ν_of_summable {f : ℤ → ℝ}
    (hf : Summable (fun n : ℕ => stepProb n * |f (stepVal n)|)) :
    Integrable f ν := by
  unfold ν
  refine integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top) ?_
  simpa [ENNReal.toReal_ofReal (stepProb_nonneg _), Real.norm_eq_abs] using hf

lemma integral_ν_eq {f : ℤ → ℝ}
    (hf : Summable (fun n : ℕ => stepProb n * |f (stepVal n)|)) :
    ∫ x, f x ∂ν = ∑' n : ℕ, stepProb n * f (stepVal n) := by
  unfold ν
  rw [integral_sum_dirac_eq_tsum (fun _ => ENNReal.ofReal_ne_top)]
  · congr 1; ext n
    rw [ENNReal.toReal_ofReal (stepProb_nonneg n), smul_eq_mul]
  · simpa [ENNReal.toReal_ofReal (stepProb_nonneg _), Real.norm_eq_abs] using hf

lemma summable_stepProb_mul_abs_val :
    Summable (fun n : ℕ => stepProb n * |(stepVal n : ℝ)|) := by
  rw [← summable_nat_add_iff 2]
  have h : (fun j : ℕ => stepProb (j + 2) * |(stepVal (j + 2) : ℝ)|) = a := by
    ext j
    dsimp only [stepProb, stepVal]
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (M j) : (0 : ℝ) ≤ (M j : ℝ)), q_mul_M]
  rw [h]
  exact summable_a

lemma ν_integrable_coe : Integrable (fun x : ℤ => (x : ℝ)) ν :=
  integrable_ν_of_summable summable_stepProb_mul_abs_val

lemma ν_integral_coe_eq_zero : ∫ x : ℤ, (x : ℝ) ∂ν = 0 := by
  rw [integral_ν_eq summable_stepProb_mul_abs_val]
  have hsum : Summable (fun n : ℕ => stepProb n * (stepVal n : ℝ)) := by
    refine Summable.of_norm ?_
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stepProb_nonneg _)] using
      summable_stepProb_mul_abs_val
  rw [hsum.tsum_eq_zero_add]
  have h1 : Summable (fun n : ℕ => stepProb (n + 1) * (stepVal (n + 1) : ℝ)) :=
    (summable_nat_add_iff 1).mpr hsum
  rw [h1.tsum_eq_zero_add]
  have htail : (fun j : ℕ => stepProb (j + 2) * (stepVal (j + 2) : ℝ)) = a := by
    ext j
    dsimp only [stepProb, stepVal]
    rw [Int.cast_natCast, q_mul_M]
  change stepProb 0 * (stepVal 0 : ℝ) +
    (stepProb 1 * (stepVal 1 : ℝ) + ∑' j : ℕ, stepProb (j + 2) * (stepVal (j + 2) : ℝ)) = 0
  rw [htail, tsum_a]
  dsimp only [stepProb, stepVal]
  norm_num

lemma stepVal_zero : stepVal 0 = -1 := rfl
lemma stepVal_one : stepVal 1 = 0 := rfl
lemma stepVal_add_two (j : ℕ) : stepVal (j + 2) = (M j : ℤ) := rfl
lemma stepProb_zero : stepProb 0 = 1 / 2 := rfl
lemma stepProb_one : stepProb 1 = p0 := rfl
lemma stepProb_add_two (j : ℕ) : stepProb (j + 2) = q j := rfl

lemma ν_integral_trunc_eq (j : ℕ) :
    ∫ x : ℤ, (if x < (M j : ℤ) then (x : ℝ) else 0) ∂ν = -δ j := by
  let f : ℤ → ℝ := fun x => if x < (M j : ℤ) then (x : ℝ) else 0
  have hf_ge : ∀ k ≥ j, f (M k : ℤ) = 0 := fun k hk => by
    have hnot : ¬ ((M k : ℤ) < (M j : ℤ)) := by
      have := M_strictMono.monotone hk; omega
    simp only [f, if_neg hnot]
  have hf_lt : ∀ k < j, f (M k : ℤ) = (M k : ℝ) := fun k hk => by
    have hlt : (M k : ℤ) < (M j : ℤ) := by exact_mod_cast M_strictMono hk
    simp only [f, if_pos hlt, Int.cast_natCast]
  have hf_neg1 : f (-1) = -1 := by
    have hlt : (-1 : ℤ) < (M j : ℤ) := by have := M_pos j; omega
    simp only [f, if_pos hlt, Int.cast_neg, Int.cast_one]
  have hf_0 : f 0 = 0 := by simp [f]
  have hfin : ∀ n ≥ j + 2, stepProb n * f (stepVal n) = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [stepVal_add_two, hf_ge k (by omega), mul_zero]
  have hsum_abs : Summable (fun n : ℕ => stepProb n * |f (stepVal n)|) := by
    refine summable_of_ne_finset_zero (s := Finset.range (j + 2)) fun n hn => ?_
    simp only [Finset.mem_range, not_lt] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [stepVal_add_two, hf_ge k (by omega), abs_zero, mul_zero]
  change ∫ x : ℤ, f x ∂ν = -δ j
  rw [integral_ν_eq hsum_abs]
  rw [tsum_eq_sum (s := Finset.range (j + 2)) fun n hn =>
    hfin n (by simpa [Finset.mem_range] using hn)]
  have hsplit : ∑ n ∈ Finset.range (j + 2), stepProb n * f (stepVal n) =
      (∑ i ∈ Finset.range j, stepProb (i + 2) * f (stepVal (i + 2))) +
        stepProb 1 * f (stepVal 1) + stepProb 0 * f (stepVal 0) := by
    rw [Finset.sum_range_succ' (fun n => stepProb n * f (stepVal n)) (j + 1),
      Finset.sum_range_succ' (fun n => stepProb (n + 1) * f (stepVal (n + 1))) j]
  rw [hsplit, stepProb_zero, stepVal_zero, hf_neg1, stepProb_one, stepVal_one, hf_0, mul_zero,
    add_zero]
  have hmid : ∑ i ∈ Finset.range j, stepProb (i + 2) * f (stepVal (i + 2)) =
      ∑ i ∈ Finset.range j, a i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [stepProb_add_two, stepVal_add_two, hf_lt i (Finset.mem_range.mp hi), q_mul_M]
  rw [hmid, sum_a_range]
  ring

lemma ν_tail_le (j : ℕ) : (ν {x : ℤ | (M j : ℤ) ≤ x}).toReal ≤ δ j / (M j : ℝ) := by
  have hs : MeasurableSet {x : ℤ | (M j : ℤ) ≤ x} := MeasurableSet.of_discrete
  rw [ν_apply _ hs]
  have hle : ∀ n : ℕ, ENNReal.ofReal (stepProb n) *
      ({x : ℤ | (M j : ℤ) ≤ x}).indicator 1 (stepVal n) ≤
      ENNReal.ofReal (if j + 2 ≤ n then a (n - 2) / (M j : ℝ) else 0) := by
    intro n
    match n with
    | 0 =>
      have hnot : stepVal 0 ∉ {x : ℤ | (M j : ℤ) ≤ x} := by
        change ¬ ((M j : ℤ) ≤ -1); have := M_pos j; omega
      rw [Set.indicator_of_notMem hnot, mul_zero]
      exact zero_le
    | 1 =>
      have hnot : stepVal 1 ∉ {x : ℤ | (M j : ℤ) ≤ x} := by
        change ¬ ((M j : ℤ) ≤ 0); have := M_pos j; omega
      rw [Set.indicator_of_notMem hnot, mul_zero]
      exact zero_le
    | k + 2 =>
      by_cases hjk : j ≤ k
      · have hmem : stepVal (k + 2) ∈ {x : ℤ | (M j : ℤ) ≤ x} := by
          change (M j : ℤ) ≤ (M k : ℤ)
          exact_mod_cast M_strictMono.monotone hjk
        have hjk2 : j + 2 ≤ k + 2 := by omega
        rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, if_pos hjk2, Nat.add_sub_cancel]
        dsimp only [stepProb, q]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (a_pos k).le (M_pos_real j)
          (by exact_mod_cast M_strictMono.monotone hjk))
      · have hnot : stepVal (k + 2) ∉ {x : ℤ | (M j : ℤ) ≤ x} := by
          change ¬ ((M j : ℤ) ≤ (M k : ℤ))
          have : M k < M j := M_strictMono (by omega)
          omega
        rw [Set.indicator_of_notMem hnot, mul_zero]
        exact zero_le
  have hsum_rhs : Summable (fun n : ℕ => if j + 2 ≤ n then a (n - 2) / (M j : ℝ) else 0) := by
    rw [← summable_nat_add_iff (j + 2)]
    have heq : (fun k : ℕ => if j + 2 ≤ k + (j + 2) then a (k + (j + 2) - 2) / (M j : ℝ) else 0) =
        fun k => a (k + j) / (M j : ℝ) := by
      ext k; simp [Nat.add_sub_assoc]
    rw [heq]
    exact ((summable_nat_add_iff j).mpr summable_a).div_const _
  have hnonneg : ∀ n, 0 ≤ (if j + 2 ≤ n then a (n - 2) / (M j : ℝ) else 0) := fun n => by
    split_ifs
    · exact div_nonneg (a_pos _).le (M_pos_real j).le
    · exact le_rfl
  have htsum_rhs : ∑' n : ℕ, (if j + 2 ≤ n then a (n - 2) / (M j : ℝ) else 0) =
      δ j / (M j : ℝ) := by
    have hsplit := hsum_rhs.sum_add_tsum_nat_add (j + 2)
    have hzero : ∑ n ∈ Finset.range (j + 2),
        (if j + 2 ≤ n then a (n - 2) / (M j : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have : ¬ (j + 2 ≤ n) := by have := Finset.mem_range.mp hn; omega
      simp [this]
    rw [hzero, zero_add] at hsplit
    rw [← hsplit]
    have heq : (fun k : ℕ => if j + 2 ≤ k + (j + 2) then a (k + (j + 2) - 2) / (M j : ℝ) else 0) =
        fun k => a (k + j) / (M j : ℝ) := by
      ext k; simp [Nat.add_sub_assoc]
    rw [heq, tsum_div_const]
    have htail_a : ∑' k : ℕ, a (k + j) = δ j := by
      have h := summable_a.sum_add_tsum_nat_add j
      rw [tsum_a, sum_a_range] at h
      linarith
    rw [htail_a]
  have hbound : (∑' n : ℕ, ENNReal.ofReal (stepProb n) *
      ({x : ℤ | (M j : ℤ) ≤ x}).indicator 1 (stepVal n)) ≤
      ENNReal.ofReal (δ j / (M j : ℝ)) := by
    calc _ ≤ ∑' n : ℕ, ENNReal.ofReal (if j + 2 ≤ n then a (n - 2) / (M j : ℝ) else 0) :=
          ENNReal.tsum_le_tsum hle
      _ = ENNReal.ofReal (∑' n : ℕ, (if j + 2 ≤ n then a (n - 2) / (M j : ℝ) else 0)) :=
          (ENNReal.ofReal_tsum_of_nonneg hnonneg hsum_rhs).symm
      _ = ENNReal.ofReal (δ j / (M j : ℝ)) := by rw [htsum_rhs]
  calc (∑' n : ℕ, ENNReal.ofReal (stepProb n) *
        ({x : ℤ | (M j : ℤ) ≤ x}).indicator 1 (stepVal n)).toReal
      ≤ (ENNReal.ofReal (δ j / (M j : ℝ))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    _ = δ j / (M j : ℝ) := ENNReal.toReal_ofReal (div_nonneg (δ_pos j).le (M_pos_real j).le)

/-- Product probability space `Ω = ℕ → ℤ`. -/
abbrev Ω : Type := ℕ → ℤ

/-- Product probability measure `μ = ν^{⊗ ℕ}` on `ℕ → ℤ`. -/
noncomputable def μ : Measure Ω := Measure.infinitePi (fun _ : ℕ => ν)

instance isProbabilityMeasure_μ : IsProbabilityMeasure μ := by
  unfold μ; infer_instance

/-- Coordinate random variables `X i ω = ω i`. -/
def X (i : ℕ) (ω : Ω) : ℤ := ω i

/-- Partial sums `S n ω = ∑ i < n, X i ω`. -/
def S (n : ℕ) (ω : Ω) : ℤ := ∑ i ∈ Finset.range n, X i ω

/-- First-return-to-zero event at time `n`. -/
def firstReturn (n : ℕ) : Set Ω :=
  {ω | S n ω = 0 ∧ ∀ j, 1 ≤ j → j < n → S j ω ≠ 0}

/-- Time shift `shift k ω i = ω (k + i)`. -/
def shift (k : ℕ) (ω : Ω) : Ω := fun i => ω (k + i)

/-- Prefix projection `pref k ω i = ω i.val`. -/
def pref (k : ℕ) (ω : Ω) : Fin k → ℤ := fun i => ω i.val

lemma measurable_X (i : ℕ) : Measurable (X i) := measurable_pi_apply i

lemma measurable_S (n : ℕ) : Measurable (S n) :=
  Finset.measurable_sum _ fun i _ => measurable_X i

lemma measurable_shift (k : ℕ) : Measurable (shift k) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (k + i)

lemma measurable_pref (k : ℕ) : Measurable (pref k) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.val

lemma measurableSet_firstReturn (n : ℕ) : MeasurableSet (firstReturn n) := by
  have heq : firstReturn n =
      {ω | S n ω = 0} ∩ ⋂ j : ℕ, ⋂ (_ : 1 ≤ j), ⋂ (_ : j < n), {ω | S j ω ≠ 0} := by
    ext ω; simp [firstReturn]
  rw [heq]
  refine (measurable_S n (measurableSet_singleton 0)).inter ?_
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  exact (measurable_S j (measurableSet_singleton 0)).compl

lemma iIndepFun_X : iIndepFun X μ := by
  change iIndepFun (fun (i : ℕ) (ω : ℕ → ℤ) => ω i) (Measure.infinitePi (fun _ : ℕ => ν))
  exact ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ (z : ℤ) => z)
    (fun _ => measurable_id)

lemma μ_map_X (i : ℕ) : μ.map (X i) = ν := by
  change (Measure.infinitePi (fun _ : ℕ => ν)).map (fun ω : ℕ → ℤ => ω i) = ν
  exact Measure.infinitePi_map_eval (μ := fun _ : ℕ => ν) i

lemma μ_map_X_eq (i : ℕ) : μ.map (X i) = μ.map (X 0) := by
  rw [μ_map_X, μ_map_X]

lemma μ_ae_X_ge_neg_one (i : ℕ) : ∀ᵐ ω ∂μ, (-1 : ℤ) ≤ X i ω := by
  have h : ∀ᵐ x ∂(μ.map (X i)), (-1 : ℤ) ≤ x := by rw [μ_map_X]; exact ν_ae_ge_neg_one
  exact ae_of_ae_map (measurable_X i).aemeasurable h

lemma μ_ae_all_ge_neg_one : ∀ᵐ ω ∂μ, ∀ i : ℕ, (-1 : ℤ) ≤ X i ω :=
  ae_all_iff.mpr μ_ae_X_ge_neg_one

lemma shift_measurePreserving (k : ℕ) : MeasurePreserving (shift k) μ μ := by
  refine ⟨measurable_shift k, ?_⟩
  change (Measure.infinitePi (fun _ : ℕ => ν)).map (fun (ω : ℕ → ℤ) (i : ℕ) => ω (k + i)) =
    Measure.infinitePi (fun _ : ℕ => ν)
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ν) (add_right_injective k)

lemma indepFun_pref_shift (k : ℕ) : IndepFun (pref k) (shift k) μ := by
  have hle : ∀ i : ℕ, MeasurableSpace.comap (X i) inferInstance ≤
      (inferInstance : MeasurableSpace Ω) :=
    fun i => (measurable_X i).comap_le
  have hdisj : Disjoint (Set.Iio k) (Set.Ici k) :=
    Set.disjoint_left.mpr fun _ h1 h2 => by
      simp only [Set.mem_Iio, Set.mem_Ici] at h1 h2; omega
  have hind := indep_iSup_of_disjoint hle iIndepFun_X hdisj
  have hp : MeasurableSpace.comap (pref k) inferInstance ≤
      ⨆ i ∈ Set.Iio k, MeasurableSpace.comap (X i) inferInstance := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun i => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂_of_le i.val i.isLt le_rfl
  have hs : MeasurableSpace.comap (shift k) inferInstance ≤
      ⨆ i ∈ Set.Ici k, MeasurableSpace.comap (X i) inferInstance := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun j => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂_of_le (k + j) (Nat.le_add_right k j) le_rfl
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind hp) hs

lemma μ_inter_pref_shift (k : ℕ) {A : Set (Fin k → ℤ)} (hA : MeasurableSet A)
    {E : Set Ω} (hE : MeasurableSet E) :
    μ (pref k ⁻¹' A ∩ shift k ⁻¹' E) = μ (pref k ⁻¹' A) * μ E := by
  rw [(indepFun_pref_shift k).measure_inter_preimage_eq_mul A E hA hE,
    (shift_measurePreserving k).measure_preimage hE.nullMeasurableSet]

lemma period_one : ∀ n : ℕ, 0 < μ {ω | S n ω = 0} ↔ 1 ∣ n := by
  intro n
  refine ⟨fun _ => one_dvd n, fun _ => ?_⟩
  let C : Set Ω := Set.pi (Finset.range n : Set ℕ) (fun _ => ({0} : Set ℤ))
  have hsub : C ⊆ {ω | S n ω = 0} := by
    intro ω hω
    change ∑ i ∈ Finset.range n, ω i = 0
    refine Finset.sum_eq_zero fun i hi => ?_
    exact Set.mem_singleton_iff.mp (hω i hi)
  have hC : μ C = ∏ _i ∈ Finset.range n, ν {0} := by
    simpa [μ, C] using Measure.infinitePi_pi (μ := fun _ : ℕ => ν)
      (s := Finset.range n) (t := fun _ => ({0} : Set ℤ))
      (fun _ _ => measurableSet_singleton 0)
  have hpos : 0 < μ C := by
    rw [hC, Finset.prod_const, Finset.card_range, ν_zero]
    exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr p0_pos) n
  exact lt_of_lt_of_le hpos (measure_mono hsub)

end Mo281624Disproof

namespace Mo281624Disproof.Recurrence

open Mo281624Disproof

/-! ### Basic properties of partial sums, prefixes, and shifts -/

lemma S_zero (ω : Ω) : S 0 ω = 0 := by
  simp [S]

lemma S_add (k m : ℕ) (ω : Ω) : S (k + m) ω = S k ω + S m (shift k ω) := by
  simp [S, X, shift, Finset.sum_range_add]

def prefSum {k : ℕ} (r : ℕ) (hr : r ≤ k) (v : Fin k → ℤ) : ℤ :=
  ∑ i : Fin r, v ⟨i.val, lt_of_lt_of_le i.isLt hr⟩

lemma prefSum_pref {k r : ℕ} (hr : r ≤ k) (ω : Ω) : prefSum r hr (pref k ω) = S r ω := by
  simp only [prefSum, pref, S, X]
  exact Fin.sum_univ_eq_sum_range (fun i => ω i) r

lemma measurableSet_S_eq (n : ℕ) (x : ℤ) : MeasurableSet {ω | S n ω = x} :=
  measurable_S n (measurableSet_singleton x)

/-! ### Step A: Strong Law of Large Numbers -/

lemma integrable_X_real : Integrable (fun ω => (X 0 ω : ℝ)) μ := by
  have hmap : Integrable (fun x : ℤ => (x : ℝ)) (μ.map (X 0)) := by
    rw [μ_map_X]
    exact ν_integrable_coe
  have hmeas : AEStronglyMeasurable (fun x : ℤ => (x : ℝ)) (μ.map (X 0)) :=
    (measurable_of_countable (fun x : ℤ => (x : ℝ))).aestronglyMeasurable
  exact (integrable_map_measure hmeas (measurable_X 0).aemeasurable).mp hmap

lemma integral_X_real : ∫ ω, (X 0 ω : ℝ) ∂μ = 0 := by
  have hmeas : AEStronglyMeasurable (fun x : ℤ => (x : ℝ)) (μ.map (X 0)) :=
    (measurable_of_countable (fun x : ℤ => (x : ℝ))).aestronglyMeasurable
  rw [← integral_map (measurable_X 0).aemeasurable hmeas, μ_map_X]
  exact ν_integral_coe_eq_zero

lemma slln_S : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (S n ω : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hpair :
      Pairwise (Function.onFun (fun x1 x2 => IndepFun x1 x2 μ) (fun i ω => (X i ω : ℝ))) := by
    intro i j hij
    exact (iIndepFun_X.indepFun hij).comp (measurable_of_countable _) (measurable_of_countable _)
  have hident : ∀ i : ℕ, IdentDistrib (fun ω => (X i ω : ℝ)) (fun ω => (X 0 ω : ℝ)) μ μ := by
    intro i
    have hX : IdentDistrib (X i) (X 0) μ μ :=
      ⟨(measurable_X i).aemeasurable, (measurable_X 0).aemeasurable, μ_map_X_eq i⟩
    exact hX.comp (measurable_of_countable (fun x : ℤ => (x : ℝ)))
  have hslln := ProbabilityTheory.strong_law_ae_real (fun i ω => (X i ω : ℝ))
    integrable_X_real hpair hident
  rw [integral_X_real] at hslln
  filter_upwards [hslln] with ω hω
  have hcast : (fun n : ℕ => (S n ω : ℝ) / (n : ℝ)) =
      (fun n : ℕ => (∑ i ∈ Finset.range n, (X i ω : ℝ)) / (n : ℝ)) := by
    ext n
    simp [S]
  rw [hcast]
  exact hω

/-! ### Step B: Expected visit counts satisfy `U x ≤ U 0` -/

noncomputable def U (x : ℤ) : ℝ≥0∞ := ∑' n : ℕ, μ {ω | S n ω = x}

def firstHit (x : ℤ) (k : ℕ) : Set Ω := {ω | S k ω = x ∧ ∀ r < k, S r ω ≠ x}

lemma firstHit_eq_preimage (x : ℤ) (k : ℕ) :
    firstHit x k =
      pref k ⁻¹' {v : Fin k → ℤ | prefSum k le_rfl v = x ∧
        ∀ r (hr : r < k), prefSum r hr.le v ≠ x} := by
  ext ω
  simp only [firstHit, Set.mem_preimage, Set.mem_ofPred_eq, prefSum_pref]

lemma measurableSet_firstHit (x : ℤ) (k : ℕ) : MeasurableSet (firstHit x k) := by
  rw [firstHit_eq_preimage]
  exact measurable_pref k MeasurableSet.of_discrete

lemma pairwise_disjoint_firstHit (x : ℤ) : Pairwise (Function.onFun Disjoint (firstHit x)) := by
  intro k1 k2 hne
  refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h2.2 k1 hlt h1.1
  · exact h1.2 k2 hgt h2.1

lemma μ_firstHit_inter_shift (x : ℤ) (k : ℕ) {E : Set Ω} (hE : MeasurableSet E) :
    μ (firstHit x k ∩ shift k ⁻¹' E) = μ (firstHit x k) * μ E := by
  rw [firstHit_eq_preimage]
  exact μ_inter_pref_shift k MeasurableSet.of_discrete hE

lemma μ_S_eq_partition (x : ℤ) (n : ℕ) :
    μ {ω | S n ω = x} =
      ∑ k ∈ Finset.range (n + 1), μ (firstHit x k) * μ {ω | S (n - k) ω = 0} := by
  classical
  have hpart : {ω | S n ω = x} =
      ⋃ k ∈ Finset.range (n + 1),
        (firstHit x k ∩ shift k ⁻¹' {ω | S (n - k) ω = 0}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Finset.mem_range]
    constructor
    · intro hω
      let k := Nat.find (⟨n, hω⟩ : ∃ r, S r ω = x)
      have hk_eq : S k ω = x := Nat.find_spec (⟨n, hω⟩ : ∃ r, S r ω = x)
      have hk_le : k ≤ n := Nat.find_min' (⟨n, hω⟩ : ∃ r, S r ω = x) hω
      have hk_min : ∀ r < k, S r ω ≠ x := fun r hr =>
        Nat.find_min (⟨n, hω⟩ : ∃ r, S r ω = x) hr
      refine ⟨k, Nat.lt_succ_of_le hk_le, ⟨hk_eq, hk_min⟩, ?_⟩
      have hadd := S_add k (n - k) ω
      rw [Nat.add_sub_of_le hk_le, hω, hk_eq] at hadd
      omega
    · rintro ⟨k, hk_lt, ⟨hk_eq, _⟩, hshift⟩
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp hk_lt
      have hadd := S_add k (n - k) ω
      rw [Nat.add_sub_of_le hk_le, hk_eq, hshift, add_zero] at hadd
      exact hadd
  have hdisj : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint
      (fun k => firstHit x k ∩ shift k ⁻¹' {ω | S (n - k) ω = 0}) := by
    intro k1 _ k2 _ hne
    exact ((pairwise_disjoint_firstHit x hne).mono Set.inter_subset_left Set.inter_subset_left)
  have hmeas : ∀ k ∈ Finset.range (n + 1),
      MeasurableSet (firstHit x k ∩ shift k ⁻¹' {ω | S (n - k) ω = 0}) := fun k _ =>
    (measurableSet_firstHit x k).inter (measurable_shift k (measurableSet_S_eq (n - k) 0))
  rw [hpart, measure_biUnion_finset hdisj hmeas]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact μ_firstHit_inter_shift x k (measurableSet_S_eq (n - k) 0)

lemma U_le_U_zero (x : ℤ) : U x ≤ U 0 := by
  have hU : U x = (∑' k : ℕ, μ (firstHit x k)) * U 0 := by
    unfold U
    have hstep1 : ∀ n : ℕ, μ {ω | S n ω = x} =
        ∑' k : ℕ, if k ≤ n then μ (firstHit x k) * μ {ω | S (n - k) ω = 0} else 0 := by
      intro n
      rw [μ_S_eq_partition x n, tsum_eq_sum (s := Finset.range (n + 1))]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [if_pos hk_le]
      · intro k hk
        have hnot : ¬ k ≤ n := by
          simp only [Finset.mem_range] at hk
          omega
        rw [if_neg hnot]
    simp_rw [hstep1]
    rw [ENNReal.tsum_comm]
    have hinner : ∀ k : ℕ,
        (∑' n : ℕ, if k ≤ n then μ (firstHit x k) * μ {ω | S (n - k) ω = 0} else 0) =
          μ (firstHit x k) * ∑' m : ℕ, μ {ω | S m ω = 0} := by
      intro k
      have hshift :
          (∑' m : ℕ, if k ≤ m + k then μ (firstHit x k) * μ {ω | S (m + k - k) ω = 0} else 0) =
            ∑' n : ℕ, if k ≤ n then μ (firstHit x k) * μ {ω | S (n - k) ω = 0} else 0 := by
        refine (add_left_injective k).tsum_eq
          (f := fun n => if k ≤ n then μ (firstHit x k) * μ {ω | S (n - k) ω = 0} else 0)
          fun n hn => ?_
        have hkn : k ≤ n := by
          by_contra h
          exact hn (if_neg h)
        exact ⟨n - k, Nat.sub_add_cancel hkn⟩
      rw [← hshift]
      have hsimp : (fun m : ℕ =>
          if k ≤ m + k then μ (firstHit x k) * μ {ω | S (m + k - k) ω = 0} else 0) =
          fun m => μ (firstHit x k) * μ {ω | S m ω = 0} := by
        ext m
        rw [if_pos (Nat.le_add_left k m), Nat.add_sub_cancel]
      rw [hsimp, ENNReal.tsum_mul_left]
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right]
  have hsum_le : ∑' k : ℕ, μ (firstHit x k) ≤ 1 := by
    rw [← measure_iUnion (pairwise_disjoint_firstHit x) (measurableSet_firstHit x)]
    calc μ (⋃ k : ℕ, firstHit x k) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  rw [hU]
  calc (∑' k : ℕ, μ (firstHit x k)) * U 0 ≤ 1 * U 0 := by gcongr
    _ = U 0 := one_mul _

/-! ### Step C: Infinite expected visits to zero (`U 0 = ⊤`) -/

lemma U_zero_eq_top : U 0 = ⊤ := by
  by_contra hfin
  set C : ℝ := (U 0).toReal
  have hC_nonneg : 0 ≤ C := ENNReal.toReal_nonneg
  set ε : ℝ := 1 / (8 * (C + 1))
  have hε_pos : 0 < ε := by positivity
  let E : ℕ → Set Ω := fun m => {ω | ∀ n ≥ m, |(S n ω : ℝ)| ≤ ε * (n : ℝ)}
  have hE_mono : Monotone E := fun m1 m2 hm ω hω n hn => hω n (le_trans hm hn)
  have hE_meas : ∀ m : ℕ, MeasurableSet (E m) := fun m => by
    have heq : E m = ⋂ n : ℕ, ⋂ (_ : m ≤ n), {ω | |(S n ω : ℝ)| ≤ ε * (n : ℝ)} := by
      ext ω
      simp [E]
    rw [heq]
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
    have hm : Measurable (fun ω : Ω => |(S n ω : ℝ)|) :=
      continuous_abs.measurable.comp ((measurable_of_countable _).comp (measurable_S n))
    exact hm measurableSet_Iic
  have hae_union : ∀ᵐ ω ∂μ, ω ∈ ⋃ m : ℕ, E m := by
    filter_upwards [slln_S] with ω hω
    rw [Metric.tendsto_atTop] at hω
    obtain ⟨m, hm⟩ := hω ε hε_pos
    refine Set.mem_iUnion.mpr ⟨m, fun n hn => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [S_zero]
    · have hdist := hm n hn
      have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn_real] at hdist
      have hmul := (div_lt_iff₀ hn_real).mp hdist
      exact hmul.le
  have hμ_union : μ (⋃ m : ℕ, E m) = 1 := by
    have hmeas_union : MeasurableSet (⋃ m : ℕ, E m) := MeasurableSet.iUnion hE_meas
    rw [← prob_compl_eq_zero_iff hmeas_union]
    exact ae_iff.mp hae_union
  have htend : Tendsto (fun m : ℕ => μ (E m)) atTop (𝓝 1) := by
    rw [← hμ_union]
    exact tendsto_measure_iUnion_atTop hE_mono
  have h34_lt : (3 / 4 : ℝ≥0∞) < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hev : ∀ᶠ m in atTop, (3 / 4 : ℝ≥0∞) < μ (E m) :=
    htend.eventually (Ioi_mem_nhds h34_lt)
  obtain ⟨m0, hm0⟩ := hev.exists
  set N : ℕ := 2 * m0 + 2 * ⌈C⌉₊ + 1
  have hm0_le_N : m0 ≤ N := by omega
  set K : ℕ := ⌊ε * (N : ℝ)⌋₊
  have hstep : ∀ n ∈ Finset.Ico m0 N,
      μ (E m0) ≤ ∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), μ {ω | S n ω = x} := by
    intro n hn
    have hn_ge : m0 ≤ n := (Finset.mem_Ico.mp hn).1
    have hn_lt : n < N := (Finset.mem_Ico.mp hn).2
    have hsub : E m0 ⊆ ⋃ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), {ω | S n ω = x} := by
      intro ω hω
      have hbound : |(S n ω : ℝ)| ≤ ε * (N : ℝ) := by
        calc |(S n ω : ℝ)| ≤ ε * (n : ℝ) := hω n hn_ge
          _ ≤ ε * (N : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hn_lt.le) hε_pos.le
      have hnatAbs_cast : ((S n ω).natAbs : ℝ) = |(S n ω : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      have hnatAbs_le : (S n ω).natAbs ≤ K := Nat.le_floor (by rwa [hnatAbs_cast])
      refine Set.mem_iUnion₂.mpr ⟨S n ω, ?_, rfl⟩
      rw [Finset.mem_Icc]
      omega
    calc μ (E m0) ≤ μ (⋃ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), {ω | S n ω = x}) :=
          measure_mono hsub
      _ ≤ ∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), μ {ω | S n ω = x} :=
          measure_biUnion_finset_le _ _
  have hcard_Icc : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
    rw [Int.card_Icc]
    omega
  have hineq_ennreal : ((N - m0 : ℕ) : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ≤
      ((2 * K + 1 : ℕ) : ℝ≥0∞) * U 0 := by
    calc ((N - m0 : ℕ) : ℝ≥0∞) * (3 / 4 : ℝ≥0∞)
        ≤ ((N - m0 : ℕ) : ℝ≥0∞) * μ (E m0) := by gcongr
      _ = ∑ _n ∈ Finset.Ico m0 N, μ (E m0) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.Ico m0 N, ∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), μ {ω | S n ω = x} :=
          Finset.sum_le_sum hstep
      _ = ∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ∑ n ∈ Finset.Ico m0 N, μ {ω | S n ω = x} :=
          Finset.sum_comm
      _ ≤ ∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), U x :=
          Finset.sum_le_sum fun x _ => ENNReal.sum_le_tsum (Finset.Ico m0 N)
      _ ≤ ∑ _x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), U 0 :=
          Finset.sum_le_sum fun x _ => U_le_U_zero x
      _ = ((2 * K + 1 : ℕ) : ℝ≥0∞) * U 0 := by
          rw [Finset.sum_const, hcard_Icc, nsmul_eq_mul]
  have hrhs_ne_top : ((2 * K + 1 : ℕ) : ℝ≥0∞) * U 0 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin
  have hineq_real := ENNReal.toReal_mono hrhs_ne_top hineq_ennreal
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    at hineq_real
  have h34_toReal : ((3 / 4 : ℝ≥0∞)).toReal = (3 / 4 : ℝ) := by
    rw [ENNReal.toReal_div]
    norm_num
  rw [h34_toReal] at hineq_real
  have hK_le : (K : ℝ) ≤ ε * (N : ℝ) := Nat.floor_le (by positivity)
  have h2εC : 2 * ε * C ≤ 1 / 4 := by
    have hpos : (0 : ℝ) < 4 * (C + 1) := by linarith
    have heq : 2 * ε * C = C / (4 * (C + 1)) := by
      dsimp only [ε]
      field_simp
      ring
    rw [heq, div_le_iff₀ hpos]
    linarith
  have hsub_cast : ((N - m0 : ℕ) : ℝ) = (N : ℝ) - (m0 : ℝ) := Nat.cast_sub hm0_le_N
  rw [hsub_cast] at hineq_real
  have hupper : ((2 * K + 1 : ℕ) : ℝ) * C ≤ (1 / 4 : ℝ) * (N : ℝ) + C := by
    have h1 : ((2 * K + 1 : ℕ) : ℝ) ≤ 2 * ε * (N : ℝ) + 1 := by
      push_cast
      linarith
    have h2 : ((2 * K + 1 : ℕ) : ℝ) * C ≤ (2 * ε * (N : ℝ) + 1) * C :=
      mul_le_mul_of_nonneg_right h1 hC_nonneg
    have h3 : (2 * ε * C) * (N : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right h2εC (Nat.cast_nonneg N)
    nlinarith
  have hC_ceil : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  have hN_cast : (N : ℝ) = 2 * (m0 : ℝ) + 2 * (⌈C⌉₊ : ℝ) + 1 := by
    dsimp only [N]
    push_cast
    ring
  linarith

/-! ### Step D: First-return probability equals `1` -/

lemma firstReturn_eq_preimage (k : ℕ) :
    firstReturn k =
      pref k ⁻¹' {v : Fin k → ℤ | prefSum k le_rfl v = 0 ∧
        ∀ j, 1 ≤ j → (hj : j < k) → prefSum j hj.le v ≠ 0} := by
  ext ω
  simp only [firstReturn, Set.mem_preimage, Set.mem_ofPred_eq, prefSum_pref]

lemma μ_firstReturn_inter_shift (k : ℕ) {E : Set Ω} (hE : MeasurableSet E) :
    μ (firstReturn k ∩ shift k ⁻¹' E) = μ (firstReturn k) * μ E := by
  rw [firstReturn_eq_preimage]
  exact μ_inter_pref_shift k MeasurableSet.of_discrete hE

lemma pairwise_disjoint_firstReturn :
    Pairwise (Function.onFun Disjoint (fun k => firstReturn (k + 1))) := by
  intro k1 k2 hne
  refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h2.2 (k1 + 1) (Nat.succ_le_succ (Nat.zero_le k1)) (Nat.succ_lt_succ hlt) h1.1
  · exact h1.2 (k2 + 1) (Nat.succ_le_succ (Nat.zero_le k2)) (Nat.succ_lt_succ hgt) h2.1

noncomputable def q0 : ℝ≥0∞ := ∑' k : ℕ, μ (firstReturn (k + 1))

lemma q0_le_one : q0 ≤ 1 := by
  unfold q0
  rw [← measure_iUnion pairwise_disjoint_firstReturn (fun k => measurableSet_firstReturn (k + 1))]
  calc μ (⋃ k : ℕ, firstReturn (k + 1)) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
    _ = 1 := measure_univ

lemma μ_S_zero_partition {n : ℕ} (hn : 1 ≤ n) :
    μ {ω | S n ω = 0} =
      ∑ k ∈ Finset.range n, μ (firstReturn (k + 1)) * μ {ω | S (n - (k + 1)) ω = 0} := by
  classical
  have hpart : {ω | S n ω = 0} =
      ⋃ k ∈ Finset.range n,
        (firstReturn (k + 1) ∩ shift (k + 1) ⁻¹' {ω | S (n - (k + 1)) ω = 0}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Finset.mem_range]
    constructor
    · intro hω
      have hex : ∃ j, 1 ≤ j ∧ S j ω = 0 := ⟨n, hn, hω⟩
      let j0 := Nat.find hex
      have hj0_spec : 1 ≤ j0 ∧ S j0 ω = 0 := Nat.find_spec hex
      have hj0_le : j0 ≤ n := Nat.find_min' hex ⟨hn, hω⟩
      let k := j0 - 1
      have hk_succ : k + 1 = j0 := Nat.sub_add_cancel hj0_spec.1
      have hk_lt : k < n := by omega
      have hk_eq : S (k + 1) ω = 0 := by rw [hk_succ]; exact hj0_spec.2
      refine ⟨k, hk_lt, ⟨hk_eq, ?_⟩, ?_⟩
      · intro j hj1 hjlt hSj
        rw [hk_succ] at hjlt
        exact Nat.find_min hex hjlt ⟨hj1, hSj⟩
      · have hadd := S_add (k + 1) (n - (k + 1)) ω
        rw [Nat.add_sub_of_le (by omega), hω, hk_eq, zero_add] at hadd
        exact hadd.symm
    · rintro ⟨k, hk_lt, ⟨hk_eq, _⟩, hshift⟩
      have hadd := S_add (k + 1) (n - (k + 1)) ω
      rw [Nat.add_sub_of_le (by omega), hk_eq, hshift, add_zero] at hadd
      exact hadd
  have hdisj : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun k => firstReturn (k + 1) ∩ shift (k + 1) ⁻¹' {ω | S (n - (k + 1)) ω = 0}) := by
    intro k1 _ k2 _ hne
    exact ((pairwise_disjoint_firstReturn hne).mono Set.inter_subset_left Set.inter_subset_left)
  have hmeas : ∀ k ∈ Finset.range n,
      MeasurableSet (firstReturn (k + 1) ∩ shift (k + 1) ⁻¹' {ω | S (n - (k + 1)) ω = 0}) :=
    fun k _ =>
      (measurableSet_firstReturn (k + 1)).inter
        (measurable_shift (k + 1) (measurableSet_S_eq (n - (k + 1)) 0))
  rw [hpart, measure_biUnion_finset hdisj hmeas]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact μ_firstReturn_inter_shift (k + 1) (measurableSet_S_eq (n - (k + 1)) 0)

lemma partialSum_U_zero_le (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), μ {ω | S n ω = 0} ≤
      1 + q0 * ∑ n ∈ Finset.range (N + 1), μ {ω | S n ω = 0} := by
  set P : ℝ≥0∞ := ∑ n ∈ Finset.range (N + 1), μ {ω | S n ω = 0}
  have hP0 : μ {ω | S 0 ω = 0} = 1 := by
    have huniv : {ω | S 0 ω = 0} = Set.univ := by
      ext ω; simp [S_zero]
    rw [huniv, measure_univ]
  have hsplit : P = (∑ m ∈ Finset.range N, μ {ω | S (m + 1) ω = 0}) + 1 := by
    dsimp only [P]
    rw [Finset.sum_range_succ', hP0]
  have htail : ∑ m ∈ Finset.range N, μ {ω | S (m + 1) ω = 0} ≤ q0 * P := by
    have hrewrite : ∑ m ∈ Finset.range N, μ {ω | S (m + 1) ω = 0} =
        ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N,
          if k ≤ m then μ (firstReturn (k + 1)) * μ {ω | S (m - k) ω = 0} else 0 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_lt : m < N := Finset.mem_range.mp hm
      rw [μ_S_zero_partition (Nat.succ_le_succ (Nat.zero_le m))]
      have hsub : Finset.range (m + 1) ⊆ Finset.range N :=
        Finset.range_mono (Nat.succ_le_of_lt hm_lt)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [if_pos hk_le, Nat.succ_sub_succ_eq_sub]
      · intro k _ hk_not
        have hnot : ¬ k ≤ m := by
          simp only [Finset.mem_range] at hk_not
          omega
        rw [if_neg hnot]
    rw [hrewrite, Finset.sum_comm]
    calc ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (if k ≤ m then μ (firstReturn (k + 1)) * μ {ω | S (m - k) ω = 0} else 0)
        ≤ ∑ k ∈ Finset.range N, μ (firstReturn (k + 1)) * P := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_lt : k < N := Finset.mem_range.mp hk
          have hfilt : (Finset.range N).filter (fun m => k ≤ m) = Finset.Ico k N := by
            ext m
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
            tauto
          rw [← Finset.sum_filter, hfilt, ← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
          have hsub_add : ∀ r : ℕ, k + r - k = r := fun r => Nat.add_sub_cancel_left k r
          simp_rw [hsub_add]
          have hsub_sum : ∑ r ∈ Finset.range (N - k), μ {ω | S r ω = 0} ≤ P :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
          gcongr
      _ = (∑ k ∈ Finset.range N, μ (firstReturn (k + 1))) * P := (Finset.sum_mul _ _ _).symm
      _ ≤ q0 * P := by
          have hq : ∑ k ∈ Finset.range N, μ (firstReturn (k + 1)) ≤ q0 :=
            ENNReal.sum_le_tsum (Finset.range N)
          gcongr
  calc P = 1 + ∑ m ∈ Finset.range N, μ {ω | S (m + 1) ω = 0} := by rw [hsplit, add_comm]
    _ ≤ 1 + q0 * P := by gcongr

lemma q0_eq_one : q0 = 1 := by
  by_contra hne
  have hq0_lt : q0 < 1 := lt_of_le_of_ne q0_le_one hne
  have hq0_real_lt : q0.toReal < 1 := by
    have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hq0_lt
    simpa using this
  have h1mq_pos : 0 < 1 - q0.toReal := sub_pos.mpr hq0_real_lt
  have hbound : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, μ {ω | S n ω = 0} ≤ ENNReal.ofReal (1 / (1 - q0.toReal)) := by
    intro N
    set P : ℝ≥0∞ := ∑ n ∈ Finset.range (N + 1), μ {ω | S n ω = 0}
    have hP_ne_top : P ≠ ⊤ := by
      refine ne_of_lt (ENNReal.sum_lt_top.mpr fun n _ => ?_)
      exact lt_of_le_of_lt (prob_le_one) ENNReal.one_lt_top
    have hrhs_ne_top : 1 + q0 * P ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
        ENNReal.mul_ne_top (ne_of_lt (lt_of_lt_of_le hq0_lt le_rfl |>.trans ENNReal.one_lt_top))
          hP_ne_top⟩
    have hle_real := ENNReal.toReal_mono hrhs_ne_top (partialSum_U_zero_le N)
    rw [ENNReal.toReal_add ENNReal.one_ne_top
        (ENNReal.mul_ne_top (ne_of_lt (lt_of_lt_of_le hq0_lt le_rfl |>.trans ENNReal.one_lt_top))
          hP_ne_top),
      ENNReal.toReal_one, ENNReal.toReal_mul] at hle_real
    have hP_real_le : P.toReal ≤ 1 / (1 - q0.toReal) := by
      rw [le_div_iff₀ h1mq_pos]
      linarith
    calc ∑ n ∈ Finset.range N, μ {ω | S n ω = 0}
        ≤ P := Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ N))
      _ = ENNReal.ofReal P.toReal := (ENNReal.ofReal_toReal hP_ne_top).symm
      _ ≤ ENNReal.ofReal (1 / (1 - q0.toReal)) := ENNReal.ofReal_le_ofReal hP_real_le
  have hU_le : U 0 ≤ ENNReal.ofReal (1 / (1 - q0.toReal)) := by
    unfold U
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le hbound
  rw [U_zero_eq_top] at hU_le
  exact not_lt_of_ge hU_le ENNReal.ofReal_lt_top

/-! ### Step E: Strong-Markov shift induction to recurrence -/

def hitAfter (m : ℕ) : Set Ω := {ω | ∃ n ≥ m, S n ω = 0}

lemma measurableSet_hitAfter (m : ℕ) : MeasurableSet (hitAfter m) := by
  have heq : hitAfter m = ⋃ n : ℕ, ⋃ (_ : m ≤ n), {ω | S n ω = 0} := by
    ext ω
    simp [hitAfter]
  rw [heq]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => measurableSet_S_eq n 0

lemma μ_hitAfter_eq_one (m : ℕ) : μ (hitAfter m) = 1 := by
  induction m with
  | zero =>
    have huniv : hitAfter 0 = Set.univ := by
      ext ω
      simp only [hitAfter, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨0, le_rfl, S_zero ω⟩
    rw [huniv, measure_univ]
  | succ m ih =>
    have hsub : ⋃ k : ℕ, (firstReturn (k + 1) ∩ shift (k + 1) ⁻¹' hitAfter m) ⊆
        hitAfter (m + 1) := by
      intro ω hω
      obtain ⟨k, hk_ret, r, hr_ge, hr_eq⟩ := Set.mem_iUnion.mp hω
      refine ⟨(k + 1) + r, by omega, ?_⟩
      rw [S_add, hk_ret.1, hr_eq, add_zero]
    have hdisj : Pairwise (Function.onFun Disjoint
        (fun k : ℕ => firstReturn (k + 1) ∩ shift (k + 1) ⁻¹' hitAfter m)) := by
      intro k1 k2 hne
      exact (pairwise_disjoint_firstReturn hne).mono Set.inter_subset_left Set.inter_subset_left
    have hmeas : ∀ k : ℕ, MeasurableSet (firstReturn (k + 1) ∩ shift (k + 1) ⁻¹' hitAfter m) :=
      fun k => (measurableSet_firstReturn (k + 1)).inter
        (measurable_shift (k + 1) (measurableSet_hitAfter m))
    have hge : 1 ≤ μ (hitAfter (m + 1)) := by
      calc (1 : ℝ≥0∞) = q0 := q0_eq_one.symm
        _ = ∑' k : ℕ, μ (firstReturn (k + 1)) * 1 := by
            simp [q0]
        _ = ∑' k : ℕ, μ (firstReturn (k + 1)) * μ (hitAfter m) := by
            rw [ih]
        _ = ∑' k : ℕ, μ (firstReturn (k + 1) ∩ shift (k + 1) ⁻¹' hitAfter m) := by
            refine tsum_congr fun k => ?_
            exact (μ_firstReturn_inter_shift (k + 1) (measurableSet_hitAfter m)).symm
        _ = μ (⋃ k : ℕ, (firstReturn (k + 1) ∩ shift (k + 1) ⁻¹' hitAfter m)) :=
            (measure_iUnion hdisj hmeas).symm
        _ ≤ μ (hitAfter (m + 1)) := measure_mono hsub
    exact le_antisymm prob_le_one hge

theorem walk_recurrent :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, S n ω = 0 := by
  have hall : ∀ m : ℕ, ∀ᵐ ω ∂μ, ω ∈ hitAfter m := fun m => by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff (measurableSet_hitAfter m)).mpr (μ_hitAfter_eq_one m)
  filter_upwards [ae_all_iff.mpr hall] with ω hω
  exact Filter.frequently_atTop.mpr hω

end Mo281624Disproof.Recurrence

namespace Mo281624Disproof.UpperBound

open Mo281624Disproof

/-!
# Exponential upper bound on first-return probabilities at scale `M j`

We prove that for every `j : ℕ`,
`μ.real (firstReturn (M j)) ≤ 384 * (B j : ℝ) ^ 3 / ((δ j) ^ 6 * (M j : ℝ) ^ 3)`.
-/

private lemma exp_le_one_add_add_sq_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
  linarith

private lemma cube_div_six_le_exp {u : ℝ} (hu : 0 ≤ u) :
    u ^ 3 / 6 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial] at h
  norm_num at h
  have hsq : 0 ≤ u ^ 2 / 2 := by positivity
  linarith

private lemma δ_le_half (j : ℕ) : δ j ≤ 1 / 2 := by
  unfold δ
  rw [pow_succ]
  have hpow : ((2 : ℝ)⁻¹) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

/-- Truncated exponential tilt function at threshold `M j`. -/
private noncomputable def truncExp (j : ℕ) (t : ℝ) (x : ℤ) : ℝ :=
  if x < (M j : ℤ) then Real.exp (t * (x : ℝ)) else 0

private lemma truncExp_nonneg (j : ℕ) (t : ℝ) (x : ℤ) : 0 ≤ truncExp j t x := by
  unfold truncExp
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

private lemma truncExp_le (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℤ) :
    truncExp j t x ≤ Real.exp (t * (M j : ℝ)) := by
  unfold truncExp
  split_ifs with hx
  · refine Real.exp_le_exp.mpr ?_
    have hxr : (x : ℝ) ≤ (M j : ℝ) := by exact_mod_cast hx.le
    exact mul_le_mul_of_nonneg_left hxr ht
  · exact (Real.exp_pos _).le

private lemma integral_ν_truncExp_eq (j : ℕ) (t : ℝ) :
    ∫ x : ℤ, truncExp j t x ∂ν =
      (1 / 2) * Real.exp (-t) + p0 +
        ∑ i ∈ Finset.range j, q i * Real.exp (t * (M i : ℝ)) := by
  have hg_ge : ∀ k ≥ j, truncExp j t (M k : ℤ) = 0 := fun k hk => by
    have hnot : ¬ ((M k : ℤ) < (M j : ℤ)) := by
      have := M_strictMono.monotone hk
      omega
    simp only [truncExp, if_neg hnot]
  have hg_lt : ∀ k < j, truncExp j t (M k : ℤ) = Real.exp (t * (M k : ℝ)) := fun k hk => by
    have hlt : (M k : ℤ) < (M j : ℤ) := by exact_mod_cast M_strictMono hk
    simp only [truncExp, if_pos hlt, Int.cast_natCast]
  have hg_neg1 : truncExp j t (-1) = Real.exp (-t) := by
    have hlt : (-1 : ℤ) < (M j : ℤ) := by have := M_pos j; omega
    simp only [truncExp, if_pos hlt, Int.cast_neg, Int.cast_one, mul_neg, mul_one]
  have hg_0 : truncExp j t 0 = 1 := by
    have hlt : (0 : ℤ) < (M j : ℤ) := by exact_mod_cast M_pos j
    simp only [truncExp, if_pos hlt, Int.cast_zero, mul_zero, Real.exp_zero]
  have hfin : ∀ n ≥ j + 2, stepProb n * truncExp j t (stepVal n) = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [stepVal_add_two, hg_ge k (by omega), mul_zero]
  have hsum_abs : Summable (fun n : ℕ => stepProb n * |truncExp j t (stepVal n)|) := by
    refine summable_of_ne_finset_zero (s := Finset.range (j + 2)) fun n hn => ?_
    simp only [Finset.mem_range, not_lt] at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [stepVal_add_two, hg_ge k (by omega), abs_zero, mul_zero]
  rw [integral_ν_eq hsum_abs]
  rw [tsum_eq_sum (s := Finset.range (j + 2)) fun n hn =>
    hfin n (by simpa [Finset.mem_range] using hn)]
  have hsplit : ∑ n ∈ Finset.range (j + 2), stepProb n * truncExp j t (stepVal n) =
      (∑ i ∈ Finset.range j, stepProb (i + 2) * truncExp j t (stepVal (i + 2))) +
        stepProb 1 * truncExp j t (stepVal 1) + stepProb 0 * truncExp j t (stepVal 0) := by
    rw [Finset.sum_range_succ' (fun n => stepProb n * truncExp j t (stepVal n)) (j + 1),
      Finset.sum_range_succ' (fun n => stepProb (n + 1) * truncExp j t (stepVal (n + 1))) j]
  rw [hsplit, stepProb_zero, stepVal_zero, hg_neg1, stepProb_one, stepVal_one, hg_0, mul_one]
  have hmid : ∑ i ∈ Finset.range j, stepProb (i + 2) * truncExp j t (stepVal (i + 2)) =
      ∑ i ∈ Finset.range j, q i * Real.exp (t * (M i : ℝ)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [stepProb_add_two, stepVal_add_two, hg_lt i (Finset.mem_range.mp hi)]
  rw [hmid]
  ring

private lemma integral_ν_truncExp_le (j : ℕ) :
    let t := δ j / (2 * (B j : ℝ))
    ∫ x : ℤ, truncExp j t x ∂ν ≤ Real.exp (- ((δ j) ^ 2 / (4 * (B j : ℝ)))) := by
  intro t
  have hδ_pos : 0 < δ j := δ_pos j
  have hδ_le : δ j ≤ 1 / 2 := δ_le_half j
  have hB_ge : (1 : ℝ) ≤ (B j : ℝ) := by exact_mod_cast B_pos j
  have hB_pos : (0 : ℝ) < (B j : ℝ) := B_pos_real j
  have ht_pos : 0 < t := div_pos hδ_pos (by linarith)
  have ht_le_one : t ≤ 1 := by
    dsimp only [t]
    rw [div_le_one (by linarith)]
    linarith
  have hexp_neg : Real.exp (-t) ≤ 1 - t + t ^ 2 := by
    have habs : |-t| ≤ 1 := by rw [abs_neg, abs_of_pos ht_pos]; exact ht_le_one
    have h := exp_le_one_add_add_sq_of_abs_le_one habs
    linarith
  have hp0_le : p0 ≤ 1 / 2 - ∑ i ∈ Finset.range j, q i := by
    unfold p0
    have hle := summable_q.sum_le_tsum (Finset.range j) (fun _ _ => q_nonneg _)
    linarith
  have hterm_le : ∀ i ∈ Finset.range j,
      q i * Real.exp (t * (M i : ℝ)) ≤ q i + t * a i + t ^ 2 * (B j : ℝ) * a i := by
    intro i hi
    have hij : i < j := Finset.mem_range.mp hi
    have hMi_le_B : (M i : ℝ) ≤ (B j : ℝ) := by exact_mod_cast M_le_B hij
    have hMi_nonneg : (0 : ℝ) ≤ (M i : ℝ) := (M_pos_real i).le
    have harg_nonneg : 0 ≤ t * (M i : ℝ) := mul_nonneg ht_pos.le hMi_nonneg
    have harg_le_one : t * (M i : ℝ) ≤ 1 := by
      have h1 : t * (M i : ℝ) ≤ t * (B j : ℝ) := mul_le_mul_of_nonneg_left hMi_le_B ht_pos.le
      have h2 : t * (B j : ℝ) = δ j / 2 := by
        dsimp only [t]
        field_simp [hB_pos.ne']
      linarith
    have habs : |t * (M i : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg harg_nonneg]
      exact harg_le_one
    have hexp_i : Real.exp (t * (M i : ℝ)) ≤ 1 + t * (M i : ℝ) + (t * (M i : ℝ)) ^ 2 :=
      exp_le_one_add_add_sq_of_abs_le_one habs
    have hmul := mul_le_mul_of_nonneg_left hexp_i (q_nonneg i)
    have hquad : q i * (t * (M i : ℝ)) ^ 2 ≤ t ^ 2 * (B j : ℝ) * a i := by
      have heq : q i * (t * (M i : ℝ)) ^ 2 = t ^ 2 * (M i : ℝ) * a i := by
        calc q i * (t * (M i : ℝ)) ^ 2
            = t ^ 2 * (M i : ℝ) * (q i * (M i : ℝ)) := by ring
          _ = t ^ 2 * (M i : ℝ) * a i := by rw [q_mul_M]
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hMi_le_B (sq_nonneg t)) (a_pos i).le
    have hlin : q i * (t * (M i : ℝ)) = t * a i := by
      calc q i * (t * (M i : ℝ)) = t * (q i * (M i : ℝ)) := by ring
        _ = t * a i := by rw [q_mul_M]
    calc q i * Real.exp (t * (M i : ℝ))
        ≤ q i * (1 + t * (M i : ℝ) + (t * (M i : ℝ)) ^ 2) := hmul
      _ = q i + q i * (t * (M i : ℝ)) + q i * (t * (M i : ℝ)) ^ 2 := by ring
      _ = q i + t * a i + q i * (t * (M i : ℝ)) ^ 2 := by rw [hlin]
      _ ≤ q i + t * a i + t ^ 2 * (B j : ℝ) * a i := by linarith
  have hsum_le : ∑ i ∈ Finset.range j, q i * Real.exp (t * (M i : ℝ)) ≤
      (∑ i ∈ Finset.range j, q i) + t * (1 / 2 - δ j) + t ^ 2 * (B j : ℝ) * (1 / 2 - δ j) := by
    calc ∑ i ∈ Finset.range j, q i * Real.exp (t * (M i : ℝ))
        ≤ ∑ i ∈ Finset.range j, (q i + t * a i + t ^ 2 * (B j : ℝ) * a i) :=
          Finset.sum_le_sum hterm_le
      _ = (∑ i ∈ Finset.range j, q i) +
            t * (∑ i ∈ Finset.range j, a i) +
            t ^ 2 * (B j : ℝ) * (∑ i ∈ Finset.range j, a i) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ i ∈ Finset.range j, q i) + t * (1 / 2 - δ j) +
            t ^ 2 * (B j : ℝ) * (1 / 2 - δ j) := by
          rw [sum_a_range]
  have hquad_comb : t ^ 2 / 2 + t ^ 2 * (B j : ℝ) * (1 / 2 - δ j) ≤ (B j : ℝ) * t ^ 2 := by
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have h1 : t ^ 2 / 2 ≤ (B j : ℝ) * t ^ 2 / 2 := by nlinarith
    have h2 : t ^ 2 * (B j : ℝ) * (1 / 2 - δ j) ≤ (B j : ℝ) * t ^ 2 / 2 := by nlinarith
    linarith
  have hpoly : ∫ x : ℤ, truncExp j t x ∂ν ≤ 1 - δ j * t + (B j : ℝ) * t ^ 2 := by
    rw [integral_ν_truncExp_eq]
    linarith
  have halg : 1 - δ j * t + (B j : ℝ) * t ^ 2 = 1 - (δ j) ^ 2 / (4 * (B j : ℝ)) := by
    dsimp only [t]
    field_simp [hB_pos.ne']
    ring
  rw [halg] at hpoly
  have hexp_bound : 1 - (δ j) ^ 2 / (4 * (B j : ℝ)) ≤
      Real.exp (- ((δ j) ^ 2 / (4 * (B j : ℝ)))) := by
    have h := Real.add_one_le_exp (- ((δ j) ^ 2 / (4 * (B j : ℝ))))
    linarith
  exact le_trans hpoly hexp_bound

private lemma step_lt_M_of_S_M_eq_zero {j : ℕ} {ω : Ω}
    (hge : ∀ i : ℕ, (-1 : ℤ) ≤ X i ω) (hS : S (M j) ω = 0)
    {i : ℕ} (hi : i ∈ Finset.range (M j)) : X i ω < (M j : ℤ) := by
  by_contra hnot
  have hbig : (M j : ℤ) ≤ X i ω := not_lt.mp hnot
  have hsplit : S (M j) ω = X i ω + ∑ k ∈ (Finset.range (M j)).erase i, X k ω := by
    unfold S
    exact (Finset.add_sum_erase (Finset.range (M j)) (fun k => X k ω) hi).symm
  have hsum_ge : ∑ k ∈ (Finset.range (M j)).erase i, (-1 : ℤ) ≤
      ∑ k ∈ (Finset.range (M j)).erase i, X k ω :=
    Finset.sum_le_sum fun k _ => hge k
  have hcard : ((Finset.range (M j)).erase i).card = M j - 1 := by
    rw [Finset.card_erase_of_mem hi, Finset.card_range]
  have hconst : ∑ _k ∈ (Finset.range (M j)).erase i, (-1 : ℤ) = - ((M j : ℤ) - 1) := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hMpos : 1 ≤ M j := M_pos j
    omega
  omega

private lemma prod_truncExp_eq_one_of_S_eq_zero {j : ℕ} (t : ℝ) {ω : Ω}
    (hS : S (M j) ω = 0) (hlt : ∀ i ∈ Finset.range (M j), X i ω < (M j : ℤ)) :
    ∏ i ∈ Finset.range (M j), truncExp j t (X i ω) = 1 := by
  have hcongr : ∏ i ∈ Finset.range (M j), truncExp j t (X i ω) =
      ∏ i ∈ Finset.range (M j), Real.exp (t * (X i ω : ℝ)) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [truncExp, if_pos (hlt i hi)]
  rw [hcongr, ← Real.exp_sum, ← Finset.mul_sum]
  have hsum : ∑ i ∈ Finset.range (M j), (X i ω : ℝ) = ((S (M j) ω : ℤ) : ℝ) := by
    unfold S
    rw [Int.cast_sum]
  rw [hsum, hS, Int.cast_zero, mul_zero, Real.exp_zero]

private lemma integral_prod_truncExp_eq (j : ℕ) (t : ℝ) :
    ∫ ω, (∏ i ∈ Finset.range (M j), truncExp j t (X i ω)) ∂μ =
      (∫ x : ℤ, truncExp j t x ∂ν) ^ (M j) := by
  have hrewrite : (fun ω : Ω => ∏ i ∈ Finset.range (M j), truncExp j t (X i ω)) =
      fun ω : Ω => ∏ i : Fin (M j), truncExp j t (X i.val ω) := by
    ext ω
    exact (Fin.prod_univ_eq_prod_range (fun i => truncExp j t (X i ω)) (M j)).symm
  rw [hrewrite]
  have hind : iIndepFun (fun i : Fin (M j) => X i.val) μ :=
    iIndepFun_X.precomp Fin.val_injective
  have hprod := hind.integral_fun_prod_comp (f := fun _ : Fin (M j) => truncExp j t)
    (fun i => (measurable_X i.val).aemeasurable)
    (fun _ => (measurable_of_countable (truncExp j t)).aestronglyMeasurable)
  rw [hprod]
  have heach : ∀ i : Fin (M j), ∫ ω, truncExp j t (X i.val ω) ∂μ = ∫ x : ℤ, truncExp j t x ∂ν := by
    intro i
    rw [← μ_map_X i.val]
    exact (integral_map (measurable_X i.val).aemeasurable
      (measurable_of_countable (truncExp j t)).aestronglyMeasurable).symm
  simp only [heach, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem firstReturn_M_le (j : ℕ) :
    μ.real (firstReturn (M j)) ≤ 384 * (B j : ℝ) ^ 3 / ((δ j) ^ 6 * (M j : ℝ) ^ 3) := by
  let t : ℝ := δ j / (2 * (B j : ℝ))
  have hδ_pos : 0 < δ j := δ_pos j
  have hB_pos : (0 : ℝ) < (B j : ℝ) := B_pos_real j
  have hM_pos : (0 : ℝ) < (M j : ℝ) := M_pos_real j
  have ht_pos : 0 < t := div_pos hδ_pos (by linarith)
  let F : Ω → ℝ := fun ω => ∏ i ∈ Finset.range (M j), truncExp j t (X i ω)
  have hF_meas : Measurable F :=
    Finset.measurable_prod _ fun i _ =>
      (measurable_of_countable (truncExp j t)).comp (measurable_X i)
  have hF_nonneg : ∀ ω : Ω, 0 ≤ F ω := fun ω =>
    Finset.prod_nonneg fun i _ => truncExp_nonneg j t (X i ω)
  have hF_int : Integrable F μ := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable
      ((Real.exp (t * (M j : ℝ))) ^ (M j)) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg ω)]
    calc F ω
        ≤ ∏ _i ∈ Finset.range (M j), Real.exp (t * (M j : ℝ)) :=
          Finset.prod_le_prod (fun i _ => truncExp_nonneg j t (X i ω))
            (fun i _ => truncExp_le j ht_pos.le (X i ω))
      _ = (Real.exp (t * (M j : ℝ))) ^ (M j) := by
          rw [Finset.prod_const, Finset.card_range]
  have hind_int : Integrable ((firstReturn (M j)).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_firstReturn (M j))
  have hae_le : (firstReturn (M j)).indicator (1 : Ω → ℝ) ≤ᵐ[μ] F := by
    filter_upwards [μ_ae_all_ge_neg_one] with ω hge
    by_cases hmem : ω ∈ firstReturn (M j)
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      have hlt : ∀ i ∈ Finset.range (M j), X i ω < (M j : ℤ) :=
        fun i hi => step_lt_M_of_S_M_eq_zero hge hmem.1 hi
      dsimp only [F]
      rw [prod_truncExp_eq_one_of_S_eq_zero t hmem.1 hlt]
    · rw [Set.indicator_of_notMem hmem]
      exact hF_nonneg ω
  have hmarkov : μ.real (firstReturn (M j)) ≤ (∫ x : ℤ, truncExp j t x ∂ν) ^ (M j) := by
    calc μ.real (firstReturn (M j))
        = ∫ ω, (firstReturn (M j)).indicator (1 : Ω → ℝ) ω ∂μ :=
          (integral_indicator_one (measurableSet_firstReturn (M j))).symm
      _ ≤ ∫ ω, F ω ∂μ := integral_mono_ae hind_int hF_int hae_le
      _ = (∫ x : ℤ, truncExp j t x ∂ν) ^ (M j) := integral_prod_truncExp_eq j t
  have hint_nonneg : 0 ≤ ∫ x : ℤ, truncExp j t x ∂ν :=
    integral_nonneg (truncExp_nonneg j t)
  have hint_le : ∫ x : ℤ, truncExp j t x ∂ν ≤ Real.exp (- ((δ j) ^ 2 / (4 * (B j : ℝ)))) :=
    integral_ν_truncExp_le j
  let u : ℝ := (δ j) ^ 2 / (4 * (B j : ℝ)) * (M j : ℝ)
  have hu_pos : 0 < u := by
    dsimp only [u]
    positivity
  have hpow_le : (∫ x : ℤ, truncExp j t x ∂ν) ^ (M j) ≤ Real.exp (-u) := by
    calc (∫ x : ℤ, truncExp j t x ∂ν) ^ (M j)
        ≤ (Real.exp (- ((δ j) ^ 2 / (4 * (B j : ℝ))))) ^ (M j) :=
          pow_le_pow_left₀ hint_nonneg hint_le (M j)
      _ = Real.exp ((M j : ℝ) * (- ((δ j) ^ 2 / (4 * (B j : ℝ))))) :=
          (Real.exp_nat_mul _ (M j)).symm
      _ = Real.exp (-u) := by
          dsimp only [u]
          congr 1
          ring
  have hexp_inv : Real.exp (-u) ≤ 6 / u ^ 3 := by
    have hcube : u ^ 3 / 6 ≤ Real.exp u := cube_div_six_le_exp hu_pos.le
    have hcube_pos : 0 < u ^ 3 / 6 := by positivity
    rw [Real.exp_neg]
    calc (Real.exp u)⁻¹ ≤ (u ^ 3 / 6)⁻¹ := inv_anti₀ hcube_pos hcube
      _ = 6 / u ^ 3 := by field_simp [hu_pos.ne']
  have hfinal_eq : 6 / u ^ 3 = 384 * (B j : ℝ) ^ 3 / ((δ j) ^ 6 * (M j : ℝ) ^ 3) := by
    dsimp only [u]
    field_simp [hδ_pos.ne', hB_pos.ne', hM_pos.ne']
    ring
  calc μ.real (firstReturn (M j))
      ≤ (∫ x : ℤ, truncExp j t x ∂ν) ^ (M j) := hmarkov
    _ ≤ Real.exp (-u) := hpow_le
    _ ≤ 6 / u ^ 3 := hexp_inv
    _ = 384 * (B j : ℝ) ^ 3 / ((δ j) ^ 6 * (M j : ℝ) ^ 3) := hfinal_eq

end Mo281624Disproof.UpperBound

namespace Mo281624Disproof.LowerBound

open Mo281624Disproof

/-! ### Step A: Discrete skip-free downward intermediate value lemma -/

private lemma S_succ_eq_zero_add_shift (n : ℕ) (ω : Ω) :
    S (n + 1) ω = X 0 ω + ∑ i ∈ Finset.range n, X i (shift 1 ω) := by
  unfold S
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change ω (i + 1) = ω (1 + i)
  rw [Nat.add_comm]

private lemma exists_firstReturn_of_jump_and_sum (j : ℕ) (ω : Ω)
    (h0 : X 0 ω = (M j : ℤ))
    (hge : ∀ i : ℕ, (-1 : ℤ) ≤ X i ω)
    (hsum : ∑ i ∈ Finset.range (L j), X i (shift 1 ω) ≤ -(M j : ℤ)) :
    ∃ k ∈ Finset.Icc (M j + 1) (L j + 1), ω ∈ firstReturn k := by
  have hSL : S (L j + 1) ω ≤ 0 := by
    rw [S_succ_eq_zero_add_shift, h0]
    linarith
  have hex : ∃ k : ℕ, 1 ≤ k ∧ S k ω ≤ 0 := ⟨L j + 1, by omega, hSL⟩
  let k : ℕ := Nat.find hex
  have hk_spec : 1 ≤ k ∧ S k ω ≤ 0 := Nat.find_spec hex
  have hk_ub : k ≤ L j + 1 := Nat.find_min' hex ⟨by omega, hSL⟩
  have hpos_of_le_M : ∀ r : ℕ, 1 ≤ r → r ≤ M j → 0 < S r ω := by
    intro r hr1 hrM
    have hr : r = (r - 1) + 1 := by omega
    rw [hr, S_succ_eq_zero_add_shift, h0]
    have hlow : -((r - 1 : ℕ) : ℤ) ≤ ∑ i ∈ Finset.range (r - 1), X i (shift 1 ω) := by
      calc -((r - 1 : ℕ) : ℤ)
          = ∑ _i ∈ Finset.range (r - 1), (-1 : ℤ) := by simp
        _ ≤ ∑ i ∈ Finset.range (r - 1), X i (shift 1 ω) :=
            Finset.sum_le_sum fun i _ => hge (1 + i)
    omega
  have hk_lb : M j + 1 ≤ k := by
    by_contra hlt
    have hpos := hpos_of_le_M k hk_spec.1 (by omega)
    omega
  have hne : ∀ r : ℕ, 1 ≤ r → r < k → S r ω ≠ 0 := by
    intro r hr1 hrk
    have hnot := Nat.find_min hex hrk
    omega
  have hSk_eq : S k ω = 0 := by
    have hk_pred_ge : 1 ≤ k - 1 := by
      have := M_pos j
      omega
    have hk_pred_lt : k - 1 < k := by omega
    have hnot := Nat.find_min hex hk_pred_lt
    have hpred_pos : 1 ≤ S (k - 1) ω := by omega
    have hk_eq : k = (k - 1) + 1 := by omega
    have hstep : S k ω = S (k - 1) ω + X (k - 1) ω := by
      conv_lhs => rw [hk_eq]
      unfold S
      rw [Finset.sum_range_succ]
    have hX : (-1 : ℤ) ≤ X (k - 1) ω := hge (k - 1)
    omega
  exact ⟨k, Finset.mem_Icc.mpr ⟨hk_lb, hk_ub⟩, hSk_eq, hne⟩

/-! ### Step B: Truncated increments and Chebyshev bound -/

private def trunc (j : ℕ) (x : ℤ) : ℝ :=
  if x < (M j : ℤ) then (x : ℝ) else 0

private def Y (j i : ℕ) (ω : Ω) : ℝ :=
  trunc j (X i ω)

private def Z (j : ℕ) : Ω → ℝ :=
  ∑ i ∈ Finset.range (L j), Y j i

private lemma measurable_trunc (j : ℕ) : Measurable (trunc j) :=
  measurable_of_countable _

private lemma measurable_Y (j i : ℕ) : Measurable (Y j i) :=
  (measurable_trunc j).comp (measurable_X i)

private lemma Z_eq_fun (j : ℕ) :
    Z j = fun ω => ∑ i ∈ Finset.range (L j), Y j i ω := by
  ext ω
  unfold Z
  rw [Finset.sum_apply]

private lemma measurable_Z (j : ℕ) : Measurable (Z j) := by
  rw [Z_eq_fun]
  exact Finset.measurable_sum _ fun i _ => measurable_Y j i

private lemma abs_trunc_stepVal_le (j n : ℕ) : |trunc j (stepVal n)| ≤ (B j : ℝ) := by
  match n with
  | 0 =>
    have hlt : (-1 : ℤ) < (M j : ℤ) := by
      have := M_pos j
      omega
    have hB : (1 : ℝ) ≤ (B j : ℝ) := by exact_mod_cast B_pos j
    rw [stepVal_zero, trunc, if_pos hlt]
    simpa using hB
  | 1 =>
    rw [stepVal_one, trunc]
    simp only [Int.cast_zero, ite_self, abs_zero]
    exact Nat.cast_nonneg (B j)
  | k + 2 =>
    rw [stepVal_add_two, trunc]
    by_cases hkj : k < j
    · have hlt : (M k : ℤ) < (M j : ℤ) := by exact_mod_cast M_strictMono hkj
      have hle : (M k : ℝ) ≤ (B j : ℝ) := by exact_mod_cast M_le_B hkj
      rw [if_pos hlt, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (M k) : (0 : ℝ) ≤ (M k : ℝ))]
      exact hle
    · have hnot : ¬ ((M k : ℤ) < (M j : ℤ)) := by
        have hmono : M j ≤ M k := M_strictMono.monotone (by omega)
        omega
      rw [if_neg hnot, abs_zero]
      exact Nat.cast_nonneg (B j)

private lemma ν_ae_abs_trunc_le (j : ℕ) : ∀ᵐ x ∂ν, |trunc j x| ≤ (B j : ℝ) := by
  rw [ae_iff, ν_apply _ MeasurableSet.of_discrete]
  refine ENNReal.tsum_eq_zero.mpr fun n => ?_
  have h : stepVal n ∉ {x : ℤ | ¬ |trunc j x| ≤ (B j : ℝ)} := by
    simp [abs_trunc_stepVal_le j n]
  rw [Set.indicator_of_notMem h, mul_zero]

private lemma μ_ae_Y_mem_Icc (j i : ℕ) :
    ∀ᵐ ω ∂μ, Y j i ω ∈ Set.Icc (-(B j : ℝ)) (B j : ℝ) := by
  have hmap : ∀ᵐ x ∂(μ.map (X i)), |trunc j x| ≤ (B j : ℝ) := by
    rw [μ_map_X]
    exact ν_ae_abs_trunc_le j
  have hae : ∀ᵐ ω ∂μ, |Y j i ω| ≤ (B j : ℝ) :=
    ae_of_ae_map (measurable_X i).aemeasurable hmap
  exact hae.mono fun ω hω => abs_le.mp hω

private lemma memLp_Y (j i : ℕ) : MemLp (Y j i) 2 μ :=
  memLp_of_bounded (μ_ae_Y_mem_Icc j i) (measurable_Y j i).aestronglyMeasurable 2

private lemma integral_Y (j i : ℕ) : ∫ ω, Y j i ω ∂μ = -δ j := by
  calc ∫ ω, Y j i ω ∂μ
      = ∫ x, trunc j x ∂(μ.map (X i)) :=
        (integral_map (measurable_X i).aemeasurable
          (measurable_trunc j).aestronglyMeasurable).symm
    _ = ∫ x, trunc j x ∂ν := by rw [μ_map_X]
    _ = -δ j := ν_integral_trunc_eq j

private lemma variance_Y_le (j i : ℕ) : variance (Y j i) μ ≤ (B j : ℝ) ^ 2 := by
  calc variance (Y j i) μ
      ≤ (((B j : ℝ) - -(B j : ℝ)) / 2) ^ 2 :=
        variance_le_sq_of_bounded (μ_ae_Y_mem_Icc j i) (measurable_Y j i).aemeasurable
    _ = (B j : ℝ) ^ 2 := by ring

private lemma iIndepFun_Y (j : ℕ) : iIndepFun (Y j) μ :=
  iIndepFun_X.comp (fun _ => trunc j) (fun _ => measurable_trunc j)

private lemma memLp_Z (j : ℕ) : MemLp (Z j) 2 μ := by
  rw [Z_eq_fun]
  exact memLp_finsetSum _ fun i _ => memLp_Y j i

private lemma integral_Z (j : ℕ) : ∫ ω, Z j ω ∂μ = -2 * (M j : ℝ) := by
  calc ∫ ω, Z j ω ∂μ
      = ∑ i ∈ Finset.range (L j), ∫ ω, Y j i ω ∂μ := by
        unfold Z
        simp_rw [Finset.sum_apply]
        exact integral_finsetSum _ fun i _ => (memLp_Y j i).integrable one_le_two
    _ = ∑ _i ∈ Finset.range (L j), (-δ j) := Finset.sum_congr rfl fun i _ => integral_Y j i
    _ = -((L j : ℝ) * δ j) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
    _ = -2 * (M j : ℝ) := by
        rw [L_mul_δ]
        ring

private lemma variance_Z_le (j : ℕ) : variance (Z j) μ ≤ (L j : ℝ) * (B j : ℝ) ^ 2 := by
  have hpair : Set.Pairwise (↑(Finset.range (L j)) : Set ℕ)
      fun i₁ i₂ => IndepFun (Y j i₁) (Y j i₂) μ :=
    fun _ _ _ _ hne => (iIndepFun_Y j).indepFun hne
  calc variance (Z j) μ
      = ∑ i ∈ Finset.range (L j), variance (Y j i) μ :=
        IndepFun.variance_sum (fun i _ => memLp_Y j i) hpair
    _ ≤ ∑ _i ∈ Finset.range (L j), (B j : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => variance_Y_le j i
    _ = (L j : ℝ) * (B j : ℝ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma measureReal_bad_le (j : ℕ) :
    μ.real {ω | -(M j : ℝ) < Z j ω} ≤ 1 / 200 := by
  have hsub : {ω | -(M j : ℝ) < Z j ω} ⊆ {ω | (M j : ℝ) ≤ |Z j ω - μ[Z j]|} := by
    intro ω hω
    have hω' : -(M j : ℝ) < Z j ω := hω
    change (M j : ℝ) ≤ |Z j ω - ∫ ω', Z j ω' ∂μ|
    rw [integral_Z j]
    have hgt : (M j : ℝ) < Z j ω - -2 * (M j : ℝ) := by linarith
    exact le_trans hgt.le (le_abs_self _)
  have hcheb_enn : μ {ω | (M j : ℝ) ≤ |Z j ω - μ[Z j]|} ≤
      ENNReal.ofReal (variance (Z j) μ / (M j : ℝ) ^ 2) :=
    meas_ge_le_variance_div_sq (memLp_Z j) (M_pos_real j)
  have hcheb_real : μ.real {ω | (M j : ℝ) ≤ |Z j ω - μ[Z j]|} ≤
      variance (Z j) μ / (M j : ℝ) ^ 2 := by
    unfold Measure.real
    calc (μ {ω | (M j : ℝ) ≤ |Z j ω - μ[Z j]|}).toReal
        ≤ (ENNReal.ofReal (variance (Z j) μ / (M j : ℝ) ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb_enn
      _ = variance (Z j) μ / (M j : ℝ) ^ 2 :=
          ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
  have hthresh : 400 * (B j : ℝ) ^ 2 ≤ (M j : ℝ) * δ j :=
    (div_le_iff₀ (δ_pos j)).mp (M_ge_cheb_thresh j)
  have hmul : 200 * ((L j : ℝ) * (B j : ℝ) ^ 2) * δ j ≤ (M j : ℝ) ^ 2 * δ j := by
    have hMpos : (0 : ℝ) < (M j : ℝ) := M_pos_real j
    have hL : (L j : ℝ) * δ j = 2 * (M j : ℝ) := L_mul_δ j
    calc 200 * ((L j : ℝ) * (B j : ℝ) ^ 2) * δ j
        = (M j : ℝ) * (400 * (B j : ℝ) ^ 2) := by
          have : 200 * ((L j : ℝ) * (B j : ℝ) ^ 2) * δ j =
              200 * ((L j : ℝ) * δ j) * (B j : ℝ) ^ 2 := by ring
          rw [this, hL]
          ring
      _ ≤ (M j : ℝ) * ((M j : ℝ) * δ j) := mul_le_mul_of_nonneg_left hthresh hMpos.le
      _ = (M j : ℝ) ^ 2 * δ j := by ring
  have hnum : 200 * ((L j : ℝ) * (B j : ℝ) ^ 2) ≤ (M j : ℝ) ^ 2 :=
    le_of_mul_le_mul_right hmul (δ_pos j)
  have hM2pos : (0 : ℝ) < (M j : ℝ) ^ 2 := sq_pos_of_pos (M_pos_real j)
  calc μ.real {ω | -(M j : ℝ) < Z j ω}
      ≤ μ.real {ω | (M j : ℝ) ≤ |Z j ω - μ[Z j]|} := measureReal_mono hsub
    _ ≤ variance (Z j) μ / (M j : ℝ) ^ 2 := hcheb_real
    _ ≤ (L j : ℝ) * (B j : ℝ) ^ 2 / (M j : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (variance_Z_le j) hM2pos.le
    _ ≤ 1 / 200 := by
        rw [div_le_div_iff₀ hM2pos (by norm_num : (0 : ℝ) < 200)]
        linarith

/-! ### Step C: Lower bound on the probability of no large jumps -/

private lemma exp_neg_two_mul_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by
    simpa [add_comm] using Real.add_one_le_exp (2 * x)
  have h2 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have h3 : 1 ≤ (1 - x) * Real.exp (2 * x) :=
    le_trans h2 (mul_le_mul_of_nonneg_left h1 (by linarith))
  have hexp_pos : 0 < Real.exp (2 * x) := Real.exp_pos (2 * x)
  have h4 : (Real.exp (2 * x))⁻¹ ≤ 1 - x := by
    rw [inv_eq_one_div, div_le_iff₀ hexp_pos]
    linarith
  simpa [Real.exp_neg, neg_mul] using h4

private lemma one_div_hundred_le_exp_neg_four : (1 : ℝ) / 100 ≤ Real.exp (-4) := by
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he4 : Real.exp 4 < 100 := by
    have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have hlt : (Real.exp 1) ^ 4 < (3 : ℝ) ^ 4 := by gcongr
    linarith [show (3 : ℝ) ^ 4 = 81 by norm_num]
  have hpos : 0 < Real.exp 4 := Real.exp_pos 4
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le hpos (by linarith)

private def E_small (j : ℕ) : Set Ω :=
  {ω | ∀ i ∈ Finset.range (L j), X i ω < (M j : ℤ)}

private lemma E_small_eq_pi (j : ℕ) :
    E_small j = Set.pi (Finset.range (L j) : Set ℕ) (fun _ => {x : ℤ | x < (M j : ℤ)}) := by
  ext ω
  simp [E_small, Set.mem_pi, X]

private lemma measurableSet_E_small (j : ℕ) : MeasurableSet (E_small j) := by
  rw [E_small_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => MeasurableSet.of_discrete

private lemma measureReal_E_small_ge (j : ℕ) : (1 : ℝ) / 100 ≤ μ.real (E_small j) := by
  have hμ_small : μ (E_small j) = (ν {x : ℤ | x < (M j : ℤ)}) ^ (L j) := by
    rw [E_small_eq_pi]
    have hpi : μ (Set.pi (Finset.range (L j) : Set ℕ) (fun _ => {x : ℤ | x < (M j : ℤ)})) =
        ∏ _i ∈ Finset.range (L j), ν {x : ℤ | x < (M j : ℤ)} := by
      simpa [μ] using Measure.infinitePi_pi (μ := fun _ : ℕ => ν)
        (s := Finset.range (L j)) (t := fun _ => {x : ℤ | x < (M j : ℤ)})
        (fun _ _ => MeasurableSet.of_discrete)
    rw [hpi, Finset.prod_const, Finset.card_range]
  have hreal_small : μ.real (E_small j) = (ν.real {x : ℤ | x < (M j : ℤ)}) ^ (L j) := by
    unfold Measure.real
    rw [hμ_small, ENNReal.toReal_pow]
  let r : ℝ := ν.real {x : ℤ | (M j : ℤ) ≤ x}
  have hcompl : ({x : ℤ | x < (M j : ℤ)} : Set ℤ) = ({x : ℤ | (M j : ℤ) ≤ x})ᶜ := by
    ext x
    simp [not_le]
  have h1sub : ν.real {x : ℤ | x < (M j : ℤ)} = 1 - r := by
    rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hLpos : (16 : ℝ) ≤ (L j : ℝ) := by exact_mod_cast L_pos j
  have hL_gt0 : (0 : ℝ) < (L j : ℝ) := by linarith
  have hdiv_eq : δ j / (M j : ℝ) = 2 / (L j : ℝ) := by
    rw [div_eq_div_iff (M_pos_real j).ne' hL_gt0.ne']
    linarith [L_mul_δ j]
  have hr_le : r ≤ 2 / (L j : ℝ) := by
    calc r = (ν {x : ℤ | (M j : ℤ) ≤ x}).toReal := rfl
      _ ≤ δ j / (M j : ℝ) := ν_tail_le j
      _ = 2 / (L j : ℝ) := hdiv_eq
  have hr_half : r ≤ 1 / 2 := by
    have h2L : (2 : ℝ) / (L j : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hL_gt0 (by norm_num : (0 : ℝ) < 2)]
      linarith
    exact le_trans hr_le h2L
  have hLr : (L j : ℝ) * r ≤ 2 := by
    calc (L j : ℝ) * r ≤ (L j : ℝ) * (2 / (L j : ℝ)) :=
          mul_le_mul_of_nonneg_left hr_le hL_gt0.le
      _ = 2 := mul_div_cancel₀ 2 hL_gt0.ne'
  rw [hreal_small, h1sub]
  calc (1 : ℝ) / 100
      ≤ Real.exp (-4) := one_div_hundred_le_exp_neg_four
    _ ≤ Real.exp ((L j : ℝ) * (-2 * r)) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (-2 * r)) ^ (L j) := Real.exp_nat_mul (-2 * r) (L j)
    _ ≤ (1 - r) ^ (L j) :=
        pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_mul_le hr0 hr_half) (L j)

/-! ### Step D: Combine with shift independence and pigeonhole -/

private def E_good (j : ℕ) : Set Ω :=
  E_small j ∩ {ω | Z j ω ≤ -(M j : ℝ)}

private lemma measurableSet_E_good (j : ℕ) : MeasurableSet (E_good j) :=
  (measurableSet_E_small j).inter (measurableSet_le (measurable_Z j) measurable_const)

private lemma measureReal_E_good_ge (j : ℕ) : (1 : ℝ) / 200 ≤ μ.real (E_good j) := by
  have hsub : E_small j ⊆ E_good j ∪ {ω | -(M j : ℝ) < Z j ω} := by
    intro ω hω
    by_cases hle : Z j ω ≤ -(M j : ℝ)
    · exact Or.inl ⟨hω, hle⟩
    · exact Or.inr (lt_of_not_ge hle)
  have hle : μ.real (E_small j) ≤ μ.real (E_good j) + μ.real {ω | -(M j : ℝ) < Z j ω} :=
    le_trans (measureReal_mono hsub) (measureReal_union_le _ _)
  linarith [measureReal_E_small_ge j, measureReal_bad_le j]

private def P_jump (j : ℕ) : Set (Fin 1 → ℤ) :=
  {v | v 0 = (M j : ℤ)}

private def A_ev (j : ℕ) : Set Ω :=
  pref 1 ⁻¹' P_jump j ∩ shift 1 ⁻¹' E_good j

private lemma measureReal_A_ev_ge (j : ℕ) : q j / 200 ≤ μ.real (A_ev j) := by
  have hP_meas : MeasurableSet (P_jump j) :=
    (measurable_pi_apply (0 : Fin 1)) (measurableSet_singleton _)
  have hpref_eq : pref 1 ⁻¹' P_jump j = X 0 ⁻¹' {(M j : ℤ)} := by
    ext ω
    rfl
  have hμ_pref : μ (pref 1 ⁻¹' P_jump j) = ENNReal.ofReal (q j) := by
    rw [hpref_eq, ← Measure.map_apply (measurable_X 0) (measurableSet_singleton _),
      μ_map_X 0, ν_M j]
  have hμ_A : μ (A_ev j) = ENNReal.ofReal (q j) * μ (E_good j) := by
    unfold A_ev
    rw [μ_inter_pref_shift 1 hP_meas (measurableSet_E_good j), hμ_pref]
  have hreal_A : μ.real (A_ev j) = q j * μ.real (E_good j) := by
    unfold Measure.real
    rw [hμ_A, ENNReal.toReal_mul, ENNReal.toReal_ofReal (q_nonneg j)]
  rw [hreal_A]
  have hgood := measureReal_E_good_ge j
  have hq := q_nonneg j
  calc q j / 200 = q j * (1 / 200) := by ring
    _ ≤ q j * μ.real (E_good j) := mul_le_mul_of_nonneg_left hgood hq

private lemma A_ev_ae_subset_biUnion_firstReturn (j : ℕ) :
    A_ev j ≤ᵐ[μ] ⋃ k ∈ Finset.Icc (M j + 1) (L j + 1), firstReturn k := by
  filter_upwards [μ_ae_all_ge_neg_one] with ω hge hA
  rcases hA with ⟨h0, hsmall, hZ⟩
  have h0' : X 0 ω = (M j : ℤ) := h0
  have hZ_eq : Z j (shift 1 ω) = ((∑ i ∈ Finset.range (L j), X i (shift 1 ω) : ℤ) : ℝ) := by
    unfold Z
    rw [Finset.sum_apply, Int.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt : X i (shift 1 ω) < (M j : ℤ) := hsmall i hi
    simp only [Y, trunc, if_pos hlt]
  have hsum_real : ((∑ i ∈ Finset.range (L j), X i (shift 1 ω) : ℤ) : ℝ) ≤ ((-(M j : ℤ)) : ℝ) := by
    rw [← hZ_eq]
    simpa using hZ
  have hsum : ∑ i ∈ Finset.range (L j), X i (shift 1 ω) ≤ -(M j : ℤ) := by
    exact_mod_cast hsum_real
  obtain ⟨k, hkI, hkFR⟩ := exists_firstReturn_of_jump_and_sum j ω h0' hge hsum
  exact Set.mem_biUnion hkI hkFR

private lemma M_le_L (j : ℕ) : M j ≤ L j := by
  unfold L
  have h1 : 1 ≤ 2 ^ (j + 2) := Nat.one_le_pow _ _ (by omega)
  nlinarith

private lemma q_div_200_L_eq (j : ℕ) :
    q j / (200 * (L j : ℝ)) = (δ j) ^ 2 / (800 * (M j : ℝ) ^ 2) := by
  have hM : (M j : ℝ) ≠ 0 := (M_pos_real j).ne'
  have hδ : δ j ≠ 0 := (δ_pos j).ne'
  have hq : q j = δ j / (2 * (M j : ℝ)) := by
    unfold q
    rw [a_eq_half_δ, div_div]
  rw [hq]
  have hLδ : (L j : ℝ) * δ j = 2 * (M j : ℝ) := L_mul_δ j
  have hL_eq : (L j : ℝ) = 2 * (M j : ℝ) / δ j := by
    rw [eq_div_iff hδ]
    exact hLδ
  rw [hL_eq]
  field_simp [hM, hδ]
  norm_num

/-- For every scale `j`, there is a return time `k ∈ [M j + 1, L j + 1]`
whose first-return probability is at least `(δ j)^2 / (800 * (M j)^2)`. -/
theorem exists_firstReturn_ge (j : ℕ) :
    ∃ k : ℕ, M j + 1 ≤ k ∧ k ≤ L j + 1 ∧
      (δ j) ^ 2 / (800 * (M j : ℝ) ^ 2) ≤ μ.real (firstReturn k) := by
  let I : Finset ℕ := Finset.Icc (M j + 1) (L j + 1)
  have hI_nonempty : I.Nonempty := ⟨M j + 1, Finset.mem_Icc.mpr ⟨le_rfl, by have := M_le_L j; omega⟩⟩
  have hI_card : I.card ≤ L j := by
    simp only [I, Nat.card_Icc]
    have := M_pos j
    have := M_le_L j
    omega
  have hsum_ge : q j / 200 ≤ ∑ k ∈ I, μ.real (firstReturn k) := by
    have hmono : μ.real (A_ev j) ≤ μ.real (⋃ k ∈ I, firstReturn k) := by
      unfold Measure.real
      exact ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono_ae (A_ev_ae_subset_biUnion_firstReturn j))
    exact le_trans (measureReal_A_ev_ge j)
      (le_trans hmono (measureReal_biUnion_finset_le I firstReturn))
  have hex : ∃ k ∈ I, q j / (200 * (L j : ℝ)) ≤ μ.real (firstReturn k) := by
    by_contra hall
    simp only [not_exists, not_and, not_le] at hall
    have hlt : ∑ k ∈ I, μ.real (firstReturn k) <
        ∑ _k ∈ I, (q j / (200 * (L j : ℝ))) :=
      Finset.sum_lt_sum_of_nonempty hI_nonempty hall
    have hLpos : (0 : ℝ) < (L j : ℝ) := by
      have := L_pos j
      positivity
    have hcard_real : (I.card : ℝ) ≤ (L j : ℝ) := by exact_mod_cast hI_card
    have hrhs : ∑ _k ∈ I, (q j / (200 * (L j : ℝ))) ≤ q j / 200 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc (I.card : ℝ) * (q j / (200 * (L j : ℝ)))
          ≤ (L j : ℝ) * (q j / (200 * (L j : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_real
              (div_nonneg (q_nonneg j) (by positivity))
        _ = q j / 200 := by
            field_simp [hLpos.ne']
    linarith
  obtain ⟨k, hkI, hkge⟩ := hex
  rw [Finset.mem_Icc] at hkI
  rw [q_div_200_L_eq j] at hkge
  exact ⟨k, hkI.1, hkI.2, hkge⟩

end Mo281624Disproof.LowerBound

namespace Mo281624Disproof

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_281624.main) := by
  intro hmain
  obtain ⟨N, hN⟩ :=
    hmain Ω μ X 1 measurable_X iIndepFun_X μ_map_X_eq le_rfl
      Recurrence.walk_recurrent period_one
  have hMN_ge : N ≤ M N := id_le_M N
  have hMN_pos : 1 ≤ M N := le_trans (by norm_num) (M_ge_two N)
  obtain ⟨k, hk_lo, _hk_hi, hk_ge⟩ := LowerBound.exists_firstReturn_ge N
  have hM_le := UpperBound.firstReturn_M_le N
  have hthresh := M_gt_chernoff_thresh N
  have hδpos : 0 < δ N := δ_pos N
  have hMpos : 0 < (M N : ℝ) := M_pos_real N
  have hstrict :
      384 * (B N : ℝ) ^ 3 / ((δ N) ^ 6 * (M N : ℝ) ^ 3) <
        (δ N) ^ 2 / (800 * (M N : ℝ) ^ 2) := by
    have hmul : 307200 * (B N : ℝ) ^ 3 < (M N : ℝ) * (δ N) ^ 8 := by
      have h1 := (div_lt_iff₀ (pow_pos hδpos 8)).mp hthresh
      linarith
    have hden1 : 0 < (δ N) ^ 6 * (M N : ℝ) ^ 3 := by positivity
    have hden2 : 0 < 800 * (M N : ℝ) ^ 2 := by positivity
    rw [div_lt_div_iff₀ hden1 hden2]
    have hM2pos : 0 < (M N : ℝ) ^ 2 := sq_pos_of_pos hMpos
    have hδ6pos : 0 < (δ N) ^ 6 := pow_pos hδpos 6
    have hlhs : 384 * (B N : ℝ) ^ 3 * (800 * (M N : ℝ) ^ 2) =
        (307200 * (B N : ℝ) ^ 3) * (M N : ℝ) ^ 2 := by ring
    have hrhs : (δ N) ^ 2 * ((δ N) ^ 6 * (M N : ℝ) ^ 3) =
        ((M N : ℝ) * (δ N) ^ 8) * (M N : ℝ) ^ 2 := by ring
    rw [hlhs, hrhs]
    exact mul_lt_mul_of_pos_right hmul hM2pos
  have hlt : μ.real (firstReturn (M N)) < μ.real (firstReturn k) :=
    lt_of_le_of_lt hM_le (lt_of_lt_of_le hstrict hk_ge)
  have hle := hN (M N) hMN_ge hMN_pos (k - M N)
  have heq_k : 1 * (M N + (k - M N)) = k := by omega
  have heq_M : 1 * M N = M N := by omega
  rw [heq_k, heq_M] at hle
  exact not_lt_of_ge hle hlt

end Mo281624Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281624.main) :=
  Mo281624Disproof.disproof_aux
