import OMAStatements.S_mo_380801
import Mathlib

open MeasureTheory Filter Topology

namespace OMA.MO380801
open OMA.S_mo_380801

/-! ### Rudin-Shapiro coefficients and polynomials -/

/-- Coefficients of the Rudin-Shapiro pair `(P_k, Q_k)`. -/
def rs : ℕ → (ℕ → ℤ) × (ℕ → ℤ)
  | 0 => (fun n => if n = 0 then 1 else 0, fun n => if n = 0 then 1 else 0)
  | k + 1 => (fun n => if n < 2 ^ k then (rs k).1 n else (rs k).2 (n - 2 ^ k),
              fun n => if n < 2 ^ k then (rs k).1 n else -(rs k).2 (n - 2 ^ k))

lemma rs_zero (k : ℕ) : ∀ n, 2 ^ k ≤ n → (rs k).1 n = 0 ∧ (rs k).2 n = 0 := by
  induction k with
  | zero =>
    intro n hn
    have : n ≠ 0 := by simp at hn; omega
    simp [rs, this]
  | succ k ih =>
    intro n hn
    have h1 : ¬ n < 2 ^ k := by rw [pow_succ] at hn; omega
    have h2 : 2 ^ k ≤ n - 2 ^ k := by rw [pow_succ] at hn; omega
    simp [rs, h1, ih _ h2]

lemma rs_sq (k : ℕ) : ∀ n, n < 2 ^ k → (rs k).1 n ^ 2 = 1 ∧ (rs k).2 n ^ 2 = 1 := by
  induction k with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    simp [rs, this]
  | succ k ih =>
    intro n hn
    by_cases h1 : n < 2 ^ k
    · simp [rs, h1, ih _ h1]
    · have h2 : n - 2 ^ k < 2 ^ k := by rw [pow_succ] at hn; omega
      simp [rs, h1, ih _ h2]

lemma rs_abs (k n : ℕ) : |((rs k).1 n : ℝ)| ≤ 1 := by
  by_cases h : n < 2 ^ k
  · have h1 := (rs_sq k n h).1
    have h2 : ((rs k).1 n : ℝ) ^ 2 = 1 := by exact_mod_cast h1
    exact (sq_le_one_iff_abs_le_one _).mp h2.le
  · rw [(rs_zero k n (not_lt.mp h)).1]; simp

/-- The Rudin-Shapiro polynomials as functions. -/
noncomputable def PQ : ℕ → (ℂ → ℂ) × (ℂ → ℂ)
  | 0 => (fun _ => 1, fun _ => 1)
  | k + 1 => (fun w => (PQ k).1 w + w ^ (2 ^ k) * (PQ k).2 w,
              fun w => (PQ k).1 w - w ^ (2 ^ k) * (PQ k).2 w)

lemma PQ_sum (k : ℕ) (w : ℂ) :
    (PQ k).1 w = ∑ n ∈ Finset.range (2 ^ k), ((rs k).1 n : ℂ) * w ^ n ∧
    (PQ k).2 w = ∑ n ∈ Finset.range (2 ^ k), ((rs k).2 n : ℂ) * w ^ n := by
  induction k with
  | zero => simp [PQ, rs]
  | succ k ih =>
    have e : (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    constructor
    · rw [e, Finset.sum_range_add]
      simp only [PQ, rs]
      rw [ih.1, ih.2, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro n hn
        rw [if_pos (Finset.mem_range.mp hn)]
      · apply Finset.sum_congr rfl
        intro n _
        rw [if_neg (by omega), Nat.add_sub_cancel_left, pow_add]
        ring
    · rw [e, Finset.sum_range_add]
      simp only [PQ, rs]
      rw [ih.1, ih.2, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro n hn
        rw [if_pos (Finset.mem_range.mp hn)]
      · apply Finset.sum_congr rfl
        intro n _
        rw [if_neg (by omega), Nat.add_sub_cancel_left, pow_add]
        push_cast
        ring

lemma PQ_norm (k : ℕ) (w : ℂ) (hw : ‖w‖ = 1) :
    ‖(PQ k).1 w‖ ^ 2 + ‖(PQ k).2 w‖ ^ 2 = 2 ^ (k + 1) := by
  induction k with
  | zero => simp [PQ]; norm_num
  | succ k ih =>
    simp only [PQ]
    rw [parallelogram_law_with_norm ℝ, norm_mul, norm_pow, hw, one_pow, one_mul, ih]
    ring

lemma P_bound (j : ℕ) (w : ℂ) (hw : ‖w‖ = 1) : ‖(PQ (4 * j)).1 w‖ ≤ 2 * 4 ^ j := by
  have h := PQ_norm (4 * j) w hw
  have h1 : ‖(PQ (4 * j)).1 w‖ ^ 2 ≤ (2 * 4 ^ j : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) ^ (4 * j + 1) = 2 * (4 ^ j) ^ 2 := by
      rw [pow_succ, pow_mul]; norm_num
      rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num; ring
    have h3 : (0 : ℝ) ≤ ‖(PQ (4 * j)).2 w‖ ^ 2 := sq_nonneg _
    have h4 : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
    nlinarith
  exact (abs_le_of_sq_le_sq' h1 (by positivity)).2

/-! ### The sequence `c` -/

/-- The sequence on the natural numbers: on the block `[16^j, 2·16^j)` it is `2^{-j}` times the
coefficients of the Rudin-Shapiro polynomial `P_{4j}`, and zero elsewhere. -/
noncomputable def cN (n : ℕ) : ℝ :=
  if 16 ^ Nat.log 16 n ≤ n ∧ n < 2 * 16 ^ Nat.log 16 n then
    (1 / 2 : ℝ) ^ Nat.log 16 n * ((rs (4 * Nat.log 16 n)).1 (n - 16 ^ Nat.log 16 n) : ℝ)
  else 0

lemma cN_block (j n : ℕ) (hn : n < 16 ^ j) :
    cN (16 ^ j + n) = (1 / 2 : ℝ) ^ j * ((rs (4 * j)).1 n : ℝ) := by
  have hlog : Nat.log 16 (16 ^ j + n) = j :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  unfold cN
  rw [hlog, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]

lemma cN_abs_le (n : ℕ) : |cN n| ≤ (1 / 2 : ℝ) ^ Nat.log 16 n := by
  unfold cN
  split_ifs with h
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (rs_abs _ _)
  · simp

lemma cN_abs_le_one (n : ℕ) : |cN n| ≤ 1 :=
  (cN_abs_le n).trans (pow_le_one₀ (by norm_num) (by norm_num))

lemma cN_small (J n : ℕ) (hn : 16 ^ J ≤ n) : |cN n| ≤ (1 / 2 : ℝ) ^ J :=
  (cN_abs_le n).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_log_of_pow_le (by norm_num) hn))


lemma two_pow_four_mul (j : ℕ) : (2 : ℕ) ^ (4 * j) = 16 ^ j := by rw [pow_mul]; norm_num

/-! ### Characters and the kernel integrals -/

lemma char_norm (n : ℤ) (t : ℝ) : ‖char n t‖ = 1 := by
  unfold char
  have : (-(2 * Real.pi * n * t) * Complex.I : ℂ) =
      ((-(2 * Real.pi * n * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma char_add (m n : ℤ) (t : ℝ) : char (m + n) t = char m t * char n t := by
  unfold char
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma char_zero (t : ℝ) : char 0 t = 1 := by simp [char]

lemma char_nat (n : ℕ) (t : ℝ) : char (n : ℤ) t = char 1 t ^ n := by
  unfold char
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma char_continuous (n : ℤ) : Continuous (char n) := by
  unfold char
  fun_prop

lemma integral_char (n : ℤ) : ∫ t in (0 : ℝ)..1, char n t = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp [char_zero]
  · have hc : (-(2 * Real.pi * n) * Complex.I : ℂ) ≠ 0 := by
      have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast h
      have h2 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [h1, h2, Complex.I_ne_zero]
    have he : (fun t : ℝ => char n t) =
        fun t : ℝ => Complex.exp ((-(2 * Real.pi * n) * Complex.I) * t) := by
      funext t; unfold char; congr 1; ring
    rw [he, integral_exp_mul_complex hc]
    have h1 : Complex.exp ((-(2 * Real.pi * n) * Complex.I) * ((1 : ℝ) : ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I (-n)
      rw [← this]; congr 1; push_cast; ring
    rw [h1]; simp

/-- The kernel integral `∫_0^1 e^{-2πint} / (1 - e^{-2πit} z) dt`. -/
noncomputable def J (n : ℤ) (z : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, char n t / (1 - char 1 t * z)

lemma denom_ne (z : ℂ) (hz : ‖z‖ ≠ 1) (t : ℝ) : 1 - char 1 t * z ≠ 0 := by
  intro h
  apply hz
  have h1 : char 1 t * z = 1 := by rw [sub_eq_zero] at h; exact h.symm
  have h2 := congrArg norm h1
  rw [norm_mul, char_norm, one_mul, norm_one] at h2
  exact h2

lemma kernel_continuous (n : ℤ) (z : ℂ) (hz : ‖z‖ ≠ 1) :
    Continuous (fun t : ℝ => char n t / (1 - char 1 t * z)) :=
  (char_continuous n).div (continuous_const.sub ((char_continuous 1).mul continuous_const))
    (denom_ne z hz)

lemma J_rec (n : ℤ) (z : ℂ) (hz : ‖z‖ ≠ 1) :
    J n z = (if n = 0 then 1 else 0) + z * J (n + 1) z := by
  unfold J
  rw [← integral_char n, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_congr
    intro t _
    have hd := denom_ne z hz t
    show char n t / (1 - char 1 t * z) = char n t + z * (char (n + 1) t / (1 - char 1 t * z))
    rw [char_add]
    field_simp
    ring
  · exact (char_continuous n).intervalIntegrable _ _
  · exact (continuous_const.mul (kernel_continuous (n + 1) z hz)).intervalIntegrable _ _

lemma J_neg (k : ℕ) (z : ℂ) (hz : ‖z‖ ≠ 1) : J (-(k : ℤ)) z = z ^ k * J 0 z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [J_rec _ z hz, if_neg (by push_cast; omega)]
    have : (-((k + 1 : ℕ) : ℤ) + 1) = -(k : ℤ) := by push_cast; ring
    rw [this, ih, zero_add, pow_succ]; ring

lemma J_bound (n : ℤ) (z : ℂ) (hz : ‖z‖ ≠ 1) : ‖J n z‖ ≤ 1 / |1 - ‖z‖| := by
  unfold J
  have hpos : 0 < |1 - ‖z‖| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hz))
  have hb : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖char n t / (1 - char 1 t * z)‖ ≤ 1 / |1 - ‖z‖| := by
    intro t _
    rw [norm_div, char_norm]
    apply one_div_le_one_div_of_le hpos
    have h1 : |‖(1 : ℂ)‖ - ‖char 1 t * z‖| ≤ ‖1 - char 1 t * z‖ := abs_norm_sub_norm_le _ _
    rwa [norm_one, norm_mul, char_norm, one_mul] at h1
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa using this

lemma J_zero_outside (z : ℂ) (hz : 1 < ‖z‖) : J 0 z = 0 := by
  by_contra h
  have hne : ‖z‖ ≠ 1 := ne_of_gt hz
  have hpos : 0 < ‖J 0 z‖ := norm_pos_iff.mpr h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / |1 - ‖z‖| / ‖J 0 z‖) hz
  have h1 := J_bound (-(k : ℤ)) z hne
  rw [J_neg k z hne, norm_mul, norm_pow] at h1
  rw [div_lt_iff₀ hpos] at hk
  linarith

/-! ### The counterexample data -/

/-- The densities `φ_m(t) = ∑_{k<m} c_k e^{2πikt}`. -/
noncomputable def phi (m : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range m, (cN k : ℂ) * char (-(k : ℤ)) t

/-- The limit sequence on `ℤ`. -/
noncomputable def c (n : ℤ) : ℂ := (cN n.toNat : ℂ)

lemma cN_zero : cN 0 = 0 := by unfold cN; simp

lemma cauchy_phi (m : ℕ) (z : ℂ) (hz : ‖z‖ ≠ 1) :
    cauchyT 1 (phi m) z = ∑ k ∈ Finset.range m, (cN k : ℂ) * z ^ k * J 0 z := by
  unfold cauchyT phi
  have h1 : ∀ t : ℝ, (∑ k ∈ Finset.range m, (cN k : ℂ) * char (-(k : ℤ)) t) /
      (1 - char 1 t * z) ^ (((1 : ℝ)) : ℂ)
      = ∑ k ∈ Finset.range m, (cN k : ℂ) * (char (-(k : ℤ)) t / (1 - char 1 t * z)) := by
    intro t
    rw [Complex.ofReal_one, Complex.cpow_one, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul]
    show (cN k : ℂ) * J (-(k : ℤ)) z = _
    rw [J_neg k z hz]; ring
  · intro k _
    exact (continuous_const.mul (kernel_continuous _ z hz)).intervalIntegrable _ _

lemma coeff_phi (m : ℕ) (n : ℤ) :
    coeff (phi m) n = ∑ k ∈ Finset.range m, if n = (k : ℤ) then (cN k : ℂ) else 0 := by
  unfold coeff phi
  have h1 : ∀ t : ℝ, char n t * ∑ k ∈ Finset.range m, (cN k : ℂ) * char (-(k : ℤ)) t
      = ∑ k ∈ Finset.range m, (cN k : ℂ) * char (n - k) t := by
    intro t
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [sub_eq_add_neg, char_add]; ring
  simp_rw [h1]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul, integral_char]
    by_cases h : n = (k : ℤ)
    · simp [h]
    · have : n - (k : ℤ) ≠ 0 := sub_ne_zero.mpr h
      simp [h, this]
  · intro k _
    exact (continuous_const.mul (char_continuous _)).intervalIntegrable _ _

lemma hypII : ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℤ, ‖c n - coeff (phi m) n‖ ≤ ε := by
  intro ε hε
  obtain ⟨J', hJ⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨16 ^ J', fun m hm n => ?_⟩
  rw [coeff_phi]
  by_cases hex : ∃ k ∈ Finset.range m, n = (k : ℤ)
  · obtain ⟨k, hk, rfl⟩ := hex
    rw [Finset.sum_eq_single k]
    · simp [c, hε.le]
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (by exact_mod_cast h.symm)
    · intro h; exact absurd hk h
  · push_neg at hex
    rw [Finset.sum_eq_zero (fun k hk => if_neg (hex k hk)), sub_zero]
    unfold c
    rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases hn : n < 0
    · have h0 : n.toNat = 0 := by omega
      rw [h0, cN_zero]; simp [hε.le]
    · have hge : 16 ^ J' ≤ n.toNat := by
        by_contra hlt
        push_neg at hlt
        exact hex n.toNat (Finset.mem_range.mpr (by omega)) (by omega)
      exact (cN_small J' _ hge).trans hJ.le

lemma phi_memLp (m : ℕ) (p : ENNReal) :
    MemLp (phi m) p (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hcont : Continuous (phi m) := by
    unfold phi
    exact continuous_finsetSum _ (fun k _ => continuous_const.mul (char_continuous _))
  refine MemLp.of_bound hcont.aestronglyMeasurable (m : ℝ) (Filter.Eventually.of_forall fun t => ?_)
  unfold phi
  calc ‖∑ k ∈ Finset.range m, (cN k : ℂ) * char (-(k : ℤ)) t‖
      ≤ ∑ k ∈ Finset.range m, ‖(cN k : ℂ) * char (-(k : ℤ)) t‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range m, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul, char_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact cN_abs_le_one k
    _ = m := by simp

lemma inside (K : Set ℂ) (hK : IsCompact K) (hsub : K ⊆ Metric.ball 0 1) :
    TendstoUniformlyOn (fun m z => cauchyT 1 (phi m) z)
      (fun z => ∑' k, (cN k : ℂ) * z ^ k * J 0 z) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact tendstoUniformlyOn_empty
  obtain ⟨z0, hz0, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  have hr : ‖z0‖ < 1 := by simpa using hsub hz0
  have hM := tendstoUniformlyOn_tsum_nat (f := fun k z => (cN k : ℂ) * z ^ k * J 0 z)
    (u := fun k => ‖z0‖ ^ k * (1 / (1 - ‖z0‖))) (s := K)
    ((summable_geometric_of_lt_one (norm_nonneg _) hr).mul_right _) (by
      intro k z hz
      have hzle : ‖z‖ ≤ ‖z0‖ := hmax hz
      have hz1 : ‖z‖ ≠ 1 := by linarith
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      have hJ := J_bound 0 z hz1
      rw [abs_of_pos (by linarith : (0 : ℝ) < 1 - ‖z‖)] at hJ
      have hJ' : ‖J 0 z‖ ≤ 1 / (1 - ‖z0‖) :=
        hJ.trans (one_div_le_one_div_of_le (by linarith) (by linarith))
      have hp : ‖z‖ ^ k ≤ ‖z0‖ ^ k := pow_le_pow_left₀ (norm_nonneg _) hzle k
      have h0 : (0 : ℝ) ≤ 1 / (1 - ‖z0‖) := by
        apply div_nonneg zero_le_one; linarith
      calc |cN k| * ‖z‖ ^ k * ‖J 0 z‖ ≤ 1 * ‖z0‖ ^ k * (1 / (1 - ‖z0‖)) := by
            apply mul_le_mul _ hJ' (norm_nonneg _) (by positivity)
            exact mul_le_mul (cN_abs_le_one k) hp (by positivity) zero_le_one
        _ = ‖z0‖ ^ k * (1 / (1 - ‖z0‖)) := by ring)
  refine hM.congr (Filter.Eventually.of_forall fun m z hz => ?_)
  have hzle : ‖z‖ ≤ ‖z0‖ := hmax hz
  exact (cauchy_phi m z (by linarith)).symm

lemma outside (K : Set ℂ) (hsub : K ⊆ {z : ℂ | 1 < ‖z‖}) :
    TendstoUniformlyOn (fun m z => cauchyT 1 (phi m) z) (fun _ => 0) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine Filter.Eventually.of_forall fun m z hz => ?_
  have hz1 : 1 < ‖z‖ := hsub hz
  rw [cauchy_phi m z (ne_of_gt hz1), J_zero_outside z hz1]
  simpa using hε

/-! ### `c` is not a Fourier-Stieltjes sequence -/

lemma not_FS (ν : Measure ℝ) (h : ℝ → ℂ) (hint : Integrable h ν)
    (hc : ∀ n : ℤ, c n = ∫ t, char n t * h t ∂ν) : False := by
  have key : ∀ j : ℕ, (8 : ℝ) ^ j ≤ 2 * 4 ^ j * ∫ t, ‖h t‖ ∂ν := by
    intro j
    have hGint : ∫ t, (∑ n ∈ Finset.range (16 ^ j),
        ((rs (4 * j)).1 n : ℂ) * char ((16 ^ j + n : ℕ) : ℤ) t) * h t ∂ν
        = (((8 : ℝ) ^ j : ℝ) : ℂ) := by
      have h1 : ∀ t, (∑ n ∈ Finset.range (16 ^ j),
          ((rs (4 * j)).1 n : ℂ) * char ((16 ^ j + n : ℕ) : ℤ) t) * h t =
          ∑ n ∈ Finset.range (16 ^ j),
            ((rs (4 * j)).1 n : ℂ) * (char ((16 ^ j + n : ℕ) : ℤ) t * h t) := by
        intro t
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro n _
        ring
      simp_rw [h1]
      rw [integral_finsetSum]
      · have h2 : ∀ n ∈ Finset.range (16 ^ j),
            ∫ t, ((rs (4 * j)).1 n : ℂ) * (char ((16 ^ j + n : ℕ) : ℤ) t * h t) ∂ν
              = (((1 / 2 : ℝ) ^ j : ℝ) : ℂ) := by
          intro n hn
          have hn' : n < 16 ^ j := Finset.mem_range.mp hn
          rw [integral_const_mul, ← hc]
          unfold c
          rw [Int.toNat_natCast, cN_block j n hn']
          have hsq := (rs_sq (4 * j) n (by rw [two_pow_four_mul]; exact hn')).1
          have hsq' : (((rs (4 * j)).1 n : ℤ) : ℂ) ^ 2 = 1 := by exact_mod_cast hsq
          push_cast
          linear_combination ((1 / 2 : ℂ) ^ j) * hsq'
        rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        rw [← mul_pow]; norm_num
      · intro n _
        exact (hint.bdd_mul (c := 1) (char_continuous _).aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => (char_norm _ t).le)).const_mul _
    have hGb : ∀ t, ‖∑ n ∈ Finset.range (16 ^ j),
        ((rs (4 * j)).1 n : ℂ) * char ((16 ^ j + n : ℕ) : ℤ) t‖ ≤ 2 * 4 ^ j := by
      intro t
      have : ∑ n ∈ Finset.range (16 ^ j),
          ((rs (4 * j)).1 n : ℂ) * char ((16 ^ j + n : ℕ) : ℤ) t
          = char ((16 ^ j : ℕ) : ℤ) t * (PQ (4 * j)).1 (char 1 t) := by
        rw [(PQ_sum (4 * j) (char 1 t)).1, Finset.mul_sum, two_pow_four_mul]
        apply Finset.sum_congr rfl
        intro n _
        rw [Nat.cast_add, char_add, char_nat n]; ring
      rw [this, norm_mul, char_norm, one_mul]
      exact P_bound j _ (char_norm 1 t)
    have hle : ‖∫ t, (∑ n ∈ Finset.range (16 ^ j),
        ((rs (4 * j)).1 n : ℂ) * char ((16 ^ j + n : ℕ) : ℤ) t) * h t ∂ν‖
        ≤ ∫ t, (2 * 4 ^ j) * ‖h t‖ ∂ν := by
      apply norm_integral_le_of_norm_le (hint.norm.const_mul _)
      exact Filter.Eventually.of_forall fun t => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hGb t) (norm_nonneg _)
    rw [hGint, integral_const_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
    exact hle
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 * ∫ t, ‖h t‖ ∂ν) (by norm_num : (1 : ℝ) < 2)
  have h8 : (8 : ℝ) ^ j = 2 ^ j * 4 ^ j := by rw [← mul_pow]; norm_num
  have hk := key j
  have h4 : (0 : ℝ) < 4 ^ j := by positivity
  rw [h8] at hk
  nlinarith

end OMA.MO380801

open OMA.MO380801 OMA.S_mo_380801 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380801.main) := by
  intro hmain
  obtain ⟨ν, h, _, hint, hc⟩ := hmain 1 2 phi c
    (fun z => ∑' k, (cN k : ℂ) * z ^ k * J 0 z) (fun _ => 0)
    one_pos one_lt_two (fun m => phi_memLp m _) (fun K hK hsub => inside K hK hsub)
    (fun K _ hsub => outside K hsub) hypII
  exact not_FS ν h hint hc
