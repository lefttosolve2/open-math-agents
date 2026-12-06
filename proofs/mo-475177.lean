import OMAStatements.S_mo_475177
import Mathlib

open OMA.S_mo_475177
open PowerSeries
open scoped PowerSeries LaurentSeries

noncomputable section

private lemma part1 :
    (((1 + rootLift) ^ 2 - 1) * (1 - X) ^ 2 : PowerSeries ℤ_[2]) = X * (2 - X) := by
  have h1 : (1 - X : PowerSeries ℤ_[2]) * invOfUnit (1 - X) 1 = 1 :=
    PowerSeries.mul_invOfUnit (1 - X) 1 (by simp)
  have h2 : (1 + rootLift) * (1 - X : PowerSeries ℤ_[2]) = 1 := by
    calc (1 + rootLift) * (1 - X)
        = (1 - X) + X * (invOfUnit (1 - X) 1 * (1 - X)) := by
          simp only [rootLift]; ring
      _ = (1 - X) + X * 1 := by rw [mul_comm (invOfUnit (1 - X) 1) (1 - X), h1]
      _ = 1 := by ring
  calc (((1 + rootLift) ^ 2 - 1) * (1 - X) ^ 2 : PowerSeries ℤ_[2])
      = ((1 + rootLift) * (1 - X)) ^ 2 - (1 - X) ^ 2 := by ring
    _ = 1 ^ 2 - (1 - X) ^ 2 := by rw [h2]
    _ = X * (2 - X) := by ring

private lemma norm_two_padic : ‖(2 : ℚ_[2])‖ = 1 / 2 := by
  have h : ‖((2 : ℕ) : ℚ_[2])‖ = (2 : ℝ)⁻¹ := Padic.norm_p (p := 2)
  simpa using h

private lemma coe_two_padic : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast

private lemma two_eq_C {R : Type*} [Ring R] : (2 : PowerSeries R) = C 2 :=
  (map_ofNat C 2).symm

private lemma part2 :
    IsHenniartSeries (fun i ↦ (geometricInverse i : ℚ_[2])) := by
  refine ⟨⟨1, fun i ↦ ?_⟩, fun k ↦ ⟨k, fun j hj ↦ ?_⟩⟩
  · cases i with
    | ofNat n => simp [geometricInverse]
    | negSucc j =>
      simp only [geometricInverse, PadicInt.coe_neg, PadicInt.coe_pow,
        coe_two_padic, norm_neg, norm_pow, norm_two_padic]
      exact pow_le_one₀ (by norm_num) (by norm_num)
  · simp only [geometricInverse, PadicInt.coe_neg, PadicInt.coe_pow,
      coe_two_padic, norm_neg, norm_pow, norm_two_padic]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hj

private lemma part3 :
    ∀ i, 2 * geometricInverse i - geometricInverse (i - 1) = if i = 0 then 1 else 0 := by
  intro i
  cases i with
  | ofNat n =>
    cases n with
    | zero =>
      have h : (Int.ofNat 0 : ℤ) - 1 = Int.negSucc 0 := rfl
      rw [h]
      simp [geometricInverse]
    | succ n =>
      have h : (Int.ofNat (n + 1) : ℤ) - 1 = Int.ofNat n := by
        change (n + 1 : ℤ) - 1 = n; ring
      rw [h, if_neg (by change (n + 1 : ℤ) ≠ 0; omega)]
      simp [geometricInverse]
  | negSucc j =>
    have h : Int.negSucc j - 1 = Int.negSucc (j + 1) := by
      rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring
    rw [h, if_neg (Int.negSucc_ne_zero j)]
    simp only [geometricInverse]
    ring

private lemma inv_two_sub_X :
    (2 - X : PowerSeries ℚ_[2])⁻¹ = mk fun n ↦ ((2 : ℚ_[2])⁻¹) ^ (n + 1) := by
  let g : PowerSeries ℚ_[2] := mk fun n ↦ ((2 : ℚ_[2])⁻¹) ^ (n + 1)
  have hmul : g * (2 - X : PowerSeries ℚ_[2]) = 1 := by
    ext n
    cases n with
    | zero =>
      simp only [g, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        coeff_zero_eq_constantCoeff, map_sub, two_eq_C, constantCoeff_C,
        constantCoeff_X, sub_zero, coeff_mk, zero_add, pow_one, constantCoeff_one]
      norm_num
    | succ n =>
      rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have h1 : ∀ k ∈ Finset.range (n + 2),
          coeff k (2 - X : PowerSeries ℚ_[2]) * coeff (n + 1 - k) g =
          if k = 0 then 2 * ((2 : ℚ_[2])⁻¹) ^ (n + 2)
          else if k = 1 then -((2 : ℚ_[2])⁻¹) ^ (n + 1) else 0 := by
        intro k _
        rw [two_eq_C]
        rcases k with _ | _ | k
        · simp [g]
        · simp [g]
        · simp [coeff_X]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_ite]
      have hmem0 : (0 : ℕ) ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
      have hmem1 : (1 : ℕ) ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
      simp only [Finset.filter_eq', Finset.mem_range, hmem0, ↓reduceIte, Finset.sum_singleton,
        Finset.filter_ne', Finset.mem_erase, ne_eq, one_ne_zero, not_false_eq_true,
        Nat.lt_add_left_iff_pos, Nat.succ_pos, and_self, Finset.sum_const_zero, add_zero,
        coeff_one, Nat.succ_ne_zero, ↓reduceIte]
      have h2 : (2 : ℚ_[2]) * ((2 : ℚ_[2])⁻¹) ^ (n + 2) = ((2 : ℚ_[2])⁻¹) ^ (n + 1) := by
        rw [pow_succ', ← mul_assoc]
        norm_num
      rw [h2, add_neg_cancel]
  have hne : constantCoeff (2 - X : PowerSeries ℚ_[2]) ≠ 0 := by
    rw [two_eq_C]
    simp
  exact (PowerSeries.eq_inv_iff_mul_eq_one hne).mpr hmul |>.symm

private lemma part4 :
    ∀ n : ℕ, originInverse n = ((2 : ℚ_[2])⁻¹) ^ (n + 1) := by
  intro n
  simp [originInverse, inv_two_sub_X]

private lemma part5 : ¬ IsHenniartSeries originInverse := by
  rintro ⟨⟨B, hB⟩, _⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  have hle := hB n
  rw [part4 n] at hle
  have hnorm : ‖((2 : ℚ_[2])⁻¹) ^ (n + 1)‖ = (2 : ℝ) ^ (n + 1) := by
    rw [norm_pow, norm_inv, norm_two_padic]
    norm_num
  rw [hnorm] at hle
  have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) := by
    rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  linarith

private lemma part6 : ∀ c, correction 1 1 c = 0 := by
  intro c
  unfold correction
  simp

private lemma toZMod_two : PadicInt.toZMod (2 : ℤ_[2]) = 0 := by
  have h : (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) := by norm_num
  rw [h, map_natCast]
  rfl

private lemma part7 (L : PowerSeries ℤ_[2]) (hL : constantCoeff L = 0) :
    Summable (fun j : ℕ ↦ geometricInverse (Int.negSucc j) *
      coeff (j + 2) ((1 - X) ^ 2 * L)) ∧
    (∀ c, henniartResidue c L = (integralResidue L : ℚ_[2])) ∧
    PadicInt.toZMod (integralResidue L) = PadicInt.toZMod (coeff 2 L) := by
  have hs : Summable (fun j : ℕ ↦ geometricInverse (Int.negSucc j) *
      coeff (j + 2) ((1 - X) ^ 2 * L)) := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (by norm_num) (by norm_num) : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j))
      fun j ↦ ?_
    have hnorm_g : ‖geometricInverse (Int.negSucc j)‖ = (1 / 2 : ℝ) ^ j := by
      simp only [geometricInverse, PadicInt.norm_def, PadicInt.coe_neg,
        PadicInt.coe_pow, coe_two_padic, norm_neg, norm_pow, norm_two_padic]
    calc ‖geometricInverse (Int.negSucc j) * coeff (j + 2) ((1 - X) ^ 2 * L)‖
        ≤ ‖geometricInverse (Int.negSucc j)‖ * ‖coeff (j + 2) ((1 - X) ^ 2 * L)‖ := norm_mul_le _ _
      _ ≤ (1 / 2 : ℝ) ^ j * 1 := by
        rw [hnorm_g]
        gcongr
        exact PadicInt.norm_le_one _
      _ = (1 / 2 : ℝ) ^ j := mul_one _
  refine ⟨hs, fun c ↦ ?_, ?_⟩
  · unfold henniartResidue
    rw [part6 c, add_zero, one_mul, hL]
    simp
  · have hsum : integralResidue L =
        geometricInverse (Int.negSucc 0) * coeff 2 ((1 - X) ^ 2 * L) +
        ∑' j : ℕ, geometricInverse (Int.negSucc (j + 1)) * coeff (j + 3) ((1 - X) ^ 2 * L) := by
      simpa [integralResidue] using hs.tsum_eq_zero_add
    have hs_shift : Summable (fun j : ℕ ↦ geometricInverse (Int.negSucc j) *
        coeff (j + 3) ((1 - X) ^ 2 * L)) := by
      refine Summable.of_norm_bounded
        (summable_geometric_of_lt_one (by norm_num) (by norm_num) : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j))
        fun j ↦ ?_
      have hnorm_g : ‖geometricInverse (Int.negSucc j)‖ = (1 / 2 : ℝ) ^ j := by
        simp only [geometricInverse, PadicInt.norm_def, PadicInt.coe_neg,
          PadicInt.coe_pow, coe_two_padic, norm_neg, norm_pow, norm_two_padic]
      calc ‖geometricInverse (Int.negSucc j) * coeff (j + 3) ((1 - X) ^ 2 * L)‖
          ≤ ‖geometricInverse (Int.negSucc j)‖ * ‖coeff (j + 3) ((1 - X) ^ 2 * L)‖ := norm_mul_le _ _
        _ ≤ (1 / 2 : ℝ) ^ j * 1 := by
          rw [hnorm_g]; gcongr; exact PadicInt.norm_le_one _
        _ = (1 / 2 : ℝ) ^ j := mul_one _
    have htail : (∑' j : ℕ, geometricInverse (Int.negSucc (j + 1)) *
        coeff (j + 3) ((1 - X) ^ 2 * L)) =
        2 * ∑' j : ℕ, geometricInverse (Int.negSucc j) * coeff (j + 3) ((1 - X) ^ 2 * L) := by
      rw [← hs_shift.tsum_mul_left]
      congr 1
      ext j
      simp only [geometricInverse]
      ring
    rw [hsum, htail]
    simp only [map_add, map_mul, toZMod_two, zero_mul, add_zero]
    have hcoeff2 : coeff 2 ((1 - X : PowerSeries ℤ_[2]) ^ 2 * L) =
        coeff 2 L - 2 * coeff 1 L := by
      have hexp : (1 - X : PowerSeries ℤ_[2]) ^ 2 = 1 - C 2 * X + X ^ 2 := by
        rw [← two_eq_C]; ring
      have hX1 : coeff 2 (X * L) = coeff 1 L := by
        rw [← pow_one (X : PowerSeries ℤ_[2])]
        exact coeff_X_pow_mul L 1 1
      have hX2 : coeff 2 (X ^ 2 * L) = coeff 0 L := coeff_X_pow_mul L 2 0
      rw [hexp, add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc,
        coeff_C_mul, hX1, hX2, coeff_zero_eq_constantCoeff, hL, add_zero]
    simp only [geometricInverse, pow_zero, neg_mul, one_mul, map_neg, hcoeff2,
      map_sub, map_mul, map_one, one_mul, toZMod_two, zero_mul, sub_zero]
    have hneg : ∀ z : ZMod 2, -z = z := by decide
    exact hneg _

private lemma digit_lt_two (x : ℤ_[2]) (n : ℕ) : digit x n < 2 := by
  unfold digit
  have hlt : x.appr (n + 1) < 2 ^ (n + 1) := x.appr_lt (n + 1)
  have hdvd : 2 ^ n ∣ x.appr (n + 1) - x.appr n := x.dvd_appr_sub_appr n (n + 1) (Nat.le_succ n)
  have hmul : (x.appr (n + 1) - x.appr n) / 2 ^ n * 2 ^ n = x.appr (n + 1) - x.appr n :=
    Nat.div_mul_cancel hdvd
  rw [Nat.pow_succ'] at hlt
  have hle : x.appr n ≤ x.appr (n + 1) := x.appr_mono (Nat.le_succ n)
  have : (x.appr (n + 1) - x.appr n) / 2 ^ n * 2 ^ n < 2 * 2 ^ n := by omega
  exact (Nat.mul_lt_mul_right (by positivity : 0 < 2 ^ n)).mp this

private lemma sum_digit_eq_appr (x : ℤ_[2]) (N : ℕ) :
    ∑ n ∈ Finset.range N, (digit x n : ℤ_[2]) * 2 ^ n = (x.appr N : ℤ_[2]) := by
  induction N with
  | zero => simp [PadicInt.appr]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hle : x.appr N ≤ x.appr (N + 1) := x.appr_mono (Nat.le_succ N)
    have hdvd : 2 ^ N ∣ x.appr (N + 1) - x.appr N := x.dvd_appr_sub_appr N (N + 1) (Nat.le_succ N)
    have hnat : x.appr N + digit x N * 2 ^ N = x.appr (N + 1) := by
      unfold digit
      rw [Nat.div_mul_cancel hdvd]
      omega
    exact_mod_cast hnat

private lemma hasSum_digit (x : ℤ_[2]) :
    HasSum (fun n : ℕ ↦ (digit x n : ℤ_[2]) * 2 ^ n) x := by
  have hs : Summable (fun n : ℕ ↦ (digit x n : ℤ_[2]) * 2 ^ n) := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (by norm_num) (by norm_num) : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n))
      fun n ↦ ?_
    calc ‖(digit x n : ℤ_[2]) * 2 ^ n‖
        ≤ ‖(digit x n : ℤ_[2])‖ * ‖(2 : ℤ_[2]) ^ n‖ := norm_mul_le _ _
      _ ≤ 1 * (1 / 2 : ℝ) ^ n := by
        gcongr
        · exact PadicInt.norm_le_one _
        · rw [norm_pow, PadicInt.norm_def, coe_two_padic, norm_two_padic]
      _ = (1 / 2 : ℝ) ^ n := one_mul _
  have htend : Filter.Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (digit x n : ℤ_[2]) * 2 ^ n)
      Filter.atTop (nhds x) := by
    simp_rw [sum_digit_eq_appr]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hmem : x - (x.appr n : ℤ_[2]) ∈ Ideal.span {(2 : ℤ_[2]) ^ n} := by
      simpa using x.appr_spec n
    have hle : ‖x - (x.appr n : ℤ_[2])‖ ≤ (2 : ℝ) ^ (- (n : ℤ)) :=
      (PadicInt.norm_le_pow_iff_mem_span_pow (x - (x.appr n : ℤ_[2])) n).mpr hmem
    have hpow : (2 : ℝ) ^ (- (n : ℤ)) = (1 / 2 : ℝ) ^ n := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    have hleN : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    linarith
  have htsum := hs.hasSum.tendsto_sum_nat
  have heq : (∑' n : ℕ, (digit x n : ℤ_[2]) * 2 ^ n) = x := tendsto_nhds_unique htsum htend
  have hs' := hs.hasSum
  rwa [heq] at hs'

private lemma digit_zero_unit (u : ℤ_[2]ˣ) : digit (u : ℤ_[2]) 0 = 1 := by
  have hlt : (u : ℤ_[2]).appr 1 < 2 := by simpa using (u : ℤ_[2]).appr_lt 1
  have hne0 : (u : ℤ_[2]).appr 1 ≠ 0 := by
    intro h0
    have hmem : (u : ℤ_[2]) - 0 ∈ Ideal.span {(2 : ℤ_[2]) ^ 1} := by
      simpa [h0] using (u : ℤ_[2]).appr_spec 1
    rw [sub_zero, pow_one, Ideal.mem_span_singleton] at hmem
    have hdvd1 : (2 : ℤ_[2]) ∣ 1 := dvd_trans hmem (by rw [← u.mul_inv]; exact dvd_mul_right _ _)
    have hunit2 : IsUnit (2 : ℤ_[2]) := isUnit_of_dvd_one hdvd1
    rw [PadicInt.isUnit_iff, PadicInt.norm_def, coe_two_padic, norm_two_padic] at hunit2
    norm_num at hunit2
  have h1 : (u : ℤ_[2]).appr 1 = 1 := by omega
  unfold digit
  rw [h1]
  simp [PadicInt.appr]

private lemma ext_of_derivative {F G : PowerSeries ℚ_[2]}
    (hc : constantCoeff F = constantCoeff G)
    (hd : derivative ℚ_[2] F = derivative ℚ_[2] G) : F = G := by
  ext n
  cases n with
  | zero => simpa [coeff_zero_eq_constantCoeff] using hc
  | succ n =>
    have h := congrArg (coeff n) hd
    rw [coeff_derivative, coeff_derivative] at h
    have hne : ((n + 1 : ℕ) : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    exact mul_left_cancel₀ hne (by simpa [mul_comm] using h)

private lemma derivative_logOf {g : PowerSeries ℚ_[2]} (hg : constantCoeff g = 1) :
    g * derivative ℚ_[2] (logOf g) = derivative ℚ_[2] g := by
  have hsub : HasSubst (g - 1) := HasSubst.of_constantCoeff_zero' (by simp [hg])
  rw [logOf_eq, derivative_subst hsub, map_sub, derivative_one, sub_zero]
  have hlog : (1 + X : PowerSeries ℚ_[2]) * derivative ℚ_[2] (log ℚ_[2]) = 1 := by
    rw [deriv_log]
    ext n
    cases n with
    | zero => simp [coeff_mul]
    | succ n =>
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have h1 : ∀ k ∈ Finset.range (n + 2),
          coeff k (1 + X : PowerSeries ℚ_[2]) *
            coeff (n + 1 - k) (mk fun m ↦ algebraMap ℚ ℚ_[2] ((-1 : ℚ) ^ m)) =
          if k = 0 then (-1 : ℚ_[2]) ^ (n + 1)
          else if k = 1 then (-1 : ℚ_[2]) ^ n else 0 := by
        intro k _
        rcases k with _ | _ | k
        · simp
        · simp
        · simp [coeff_X]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_ite]
      have hmem0 : (0 : ℕ) ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
      have hmem1 : (1 : ℕ) ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
      simp only [Finset.filter_eq', Finset.mem_range, hmem0, ↓reduceIte, Finset.sum_singleton,
        Finset.filter_ne', Finset.mem_erase, ne_eq, one_ne_zero, not_false_eq_true,
        Nat.lt_add_left_iff_pos, Nat.succ_pos, and_self, Finset.sum_const_zero, add_zero,
        coeff_one, Nat.succ_ne_zero, ↓reduceIte]
      rw [pow_succ']
      ring
  have hsubst1 : g * (derivative ℚ_[2] (log ℚ_[2])).subst (g - 1) = 1 := by
    have hs := congrArg (subst (g - 1)) hlog
    rw [subst_mul hsub, subst_add hsub, ← map_one C, subst_C, map_one C, subst_X hsub] at hs
    simpa [add_sub_cancel] using hs
  rw [← mul_assoc, hsubst1, one_mul]

private lemma logOf_mul {g h : PowerSeries ℚ_[2]}
    (hg : constantCoeff g = 1) (hh : constantCoeff h = 1) :
    logOf (g * h) = logOf g + logOf h := by
  have hgh : constantCoeff (g * h) = 1 := by simp [hg, hh]
  apply ext_of_derivative
  · simp [constantCoeff_logOf hg, constantCoeff_logOf hh, constantCoeff_logOf hgh]
  · have hu : IsUnit (g * h) := isUnit_iff_constantCoeff.mpr (by simp [hgh])
    apply hu.mul_left_cancel
    calc (g * h) * derivative ℚ_[2] (logOf (g * h))
        = derivative ℚ_[2] (g * h) := derivative_logOf hgh
      _ = derivative ℚ_[2] g * h + g * derivative ℚ_[2] h := by
        rw [(derivative ℚ_[2]).leibniz g h, smul_eq_mul, smul_eq_mul]; ring
      _ = (g * derivative ℚ_[2] (logOf g)) * h + g * (h * derivative ℚ_[2] (logOf h)) := by
        rw [derivative_logOf hg, derivative_logOf hh]
      _ = (g * h) * (derivative ℚ_[2] (logOf g) + derivative ℚ_[2] (logOf h)) := by ring
      _ = (g * h) * derivative ℚ_[2] (logOf g + logOf h) := by rw [map_add]

private lemma logOf_one : logOf (1 : PowerSeries ℚ_[2]) = 0 := by
  rw [logOf_eq, sub_self]
  exact subst_zero_of_constantCoeff_zero constantCoeff_log

private lemma logOf_invOfUnit {g : PowerSeries ℚ_[2]} (hg : constantCoeff g = 1) :
    logOf (invOfUnit g 1) = - logOf g := by
  have hinv : constantCoeff (invOfUnit g 1) = 1 := by
    have h1 := congrArg constantCoeff (mul_invOfUnit g 1 (by simp [hg]))
    simp only [map_mul, hg, one_mul, map_one] at h1
    exact h1
  have hmul := logOf_mul hg hinv
  rw [mul_invOfUnit g 1 (by simp [hg]), logOf_one] at hmul
  exact eq_neg_of_add_eq_zero_right hmul.symm

private lemma logOf_expand {g : PowerSeries ℚ_[2]} (hg : constantCoeff g = 1) :
    logOf (expand 2 (by decide) g) = expand 2 (by decide) (logOf g) := by
  have hsub : HasSubst (g - 1) := HasSubst.of_constantCoeff_zero' (by simp [hg])
  rw [logOf_eq, logOf_eq,
    show (expand 2 (by decide) g - 1 : PowerSeries ℚ_[2]) = expand 2 (by decide) (g - 1) by simp]
  exact (expand_subst 2 (by decide) hsub (log ℚ_[2])).symm

private lemma henniartLog_eq {f : PowerSeries ℚ_[2]} (hf : constantCoeff f = 1) :
    henniartLog f = logOf f - C (1 / 2 : ℚ_[2]) * expand 2 (by decide) (logOf f) := by
  unfold henniartLog
  have hf2 : constantCoeff (f ^ 2) = 1 := by simp [hf]
  have he : constantCoeff (expand 2 (by decide) f) = 1 := by
    rw [constantCoeff_expand, hf]
  have heinv : constantCoeff (invOfUnit (expand 2 (by decide) f) 1) = 1 := by
    have h1 := congrArg constantCoeff (mul_invOfUnit (expand 2 (by decide) f) 1 (by simp [he]))
    simp only [map_mul, he, one_mul, map_one] at h1
    exact h1
  rw [logOf_mul hf2 heinv, sq, logOf_mul hf hf, logOf_invOfUnit he, logOf_expand hf]
  have hC : C (1 / 2 : ℚ_[2]) * (logOf f + logOf f) = logOf f := by
    have h2 : logOf f + logOf f = C (2 : ℚ_[2]) * logOf f := by
      rw [← two_eq_C, two_mul]
    rw [h2, ← mul_assoc, ← map_mul]
    norm_num
  rw [mul_add, mul_neg, hC, ← sub_eq_add_neg]

private lemma coeff_one_logOf {f : PowerSeries ℚ_[2]} (hf : constantCoeff f = 1) :
    coeff 1 (logOf f) = coeff 1 f := by
  have h := congrArg (coeff 0) (derivative_logOf hf)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa [coeff_zero_eq_constantCoeff, hf, coeff_derivative] using h

private lemma coeff_two_logOf {f : PowerSeries ℚ_[2]} (hf : constantCoeff f = 1) :
    coeff 2 (logOf f) = coeff 2 f - (coeff 1 f) ^ 2 / 2 := by
  have h := congrArg (coeff 1) (derivative_logOf hf)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    coeff_zero_eq_constantCoeff, hf, one_mul, coeff_derivative] at h
  norm_num at h
  rw [coeff_one_logOf hf] at h
  have hne : (2 : ℚ_[2]) ≠ 0 := by norm_num
  rw [eq_sub_iff_add_eq]
  field_simp [hne]
  linear_combination h

private lemma residueAtOrigin_henniartLog (f : PowerSeries ℚ_[2]) (hf : constantCoeff f = 1) :
    residueAtOrigin (henniartLog f) = coeff 1 f / 2 := by
  let L' := henniartLog f
  have hc0_log : constantCoeff (logOf f) = 0 := constantCoeff_logOf hf
  have hc0 : constantCoeff L' = 0 := by
    change constantCoeff (henniartLog f) = 0
    rw [henniartLog_eq hf, map_sub, map_mul, constantCoeff_expand, hc0_log]
    simp
  have hc1 : coeff 1 L' = coeff 1 f := by
    change coeff 1 (henniartLog f) = coeff 1 f
    rw [henniartLog_eq hf, map_sub, coeff_C_mul,
      coeff_expand_of_not_dvd 2 (by decide) (logOf f) (by decide),
      mul_zero, sub_zero, coeff_one_logOf hf]
  let reg : PowerSeries ℚ_[2] := (1 - X) ^ 2 * (2 - X)⁻¹
  have hreg0 : coeff 0 reg = 1 / 2 := by
    simp only [reg, coeff_zero_eq_constantCoeff, map_mul, map_pow, map_sub, map_one,
      constantCoeff_X, sub_zero, one_pow, one_mul, constantCoeff_inv, two_eq_C,
      constantCoeff_C, one_div]
  unfold residueAtOrigin
  change (HahnSeries.single (-1 : ℤ) (1 : ℚ_[2]) * (↑(reg * L') : LaurentSeries ℚ_[2]) +
    (↑(C (1 / 2 : ℚ_[2]) * L' : PowerSeries ℚ_[2]) : LaurentSeries ℚ_[2])).coeff 0 = coeff 1 f / 2
  rw [HahnSeries.coeff_add]
  conv_lhs =>
    arg 1
    rw [show (0 : ℤ) = (1 : ℤ) + (-1 : ℤ) by norm_num,
      HahnSeries.coeff_single_mul_add, one_mul,
      show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, LaurentSeries.coeff_coe_powerSeries]
  conv_lhs =>
    arg 2
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, LaurentSeries.coeff_coe_powerSeries,
      coeff_C_mul, coeff_zero_eq_constantCoeff, hc0, mul_zero]
  rw [add_zero]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton]
  simp only [Nat.sub_zero, Nat.sub_self, coeff_zero_eq_constantCoeff, hc0, mul_zero, add_zero, hc1]
  rw [← coeff_zero_eq_constantCoeff, hreg0]
  ring

private lemma padic_norm_sum_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ_[2])
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∑ i ∈ s, f i‖ ≤ 1 := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf _ (Finset.mem_insert_self _ _)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {b : PowerSeries R}
    (hb : constantCoeff b = 0) : ∀ {d n : ℕ}, n < d → coeff n (b ^ d) = 0 := by
  intro d
  induction d with
  | zero => intro n hn; omega
  | succ d ih =>
    intro n hn
    rw [pow_succ', coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases eq_or_ne p.1 0 with h0 | hpos
    · simp [h0, coeff_zero_eq_constantCoeff, hb]
    · have hp2 : p.2 < d := by omega
      simp [ih hp2]

private lemma norm_two_pow_div_nat_le_one (d : ℕ) (hd : 1 ≤ d) :
    ‖(2 : ℚ_[2]) ^ (d - 1) / (d : ℚ_[2])‖ ≤ 1 := by
  have hd0 : d ≠ 0 := by omega
  let v := padicValNat 2 d
  let m := d / 2 ^ v
  have hdvd : 2 ^ v ∣ d := pow_padicValNat_dvd
  have hmul : 2 ^ v * m = d := Nat.mul_div_cancel' hdvd
  have hm_odd : ¬ 2 ∣ m := by
    intro h2
    have hvdvd : 2 ^ (v + 1) ∣ d := by
      rw [pow_succ]
      rcases h2 with ⟨k, hk⟩
      exact ⟨k, by rw [← hmul, hk]; ring⟩
    have hle : v + 1 ≤ v := (padicValNat_dvd_iff_le hd0).mp hvdvd
    omega
  have hv_le : v ≤ d - 1 := by
    have h1 : v < 2 ^ v := Nat.lt_two_pow_self
    have h2 : 2 ^ v ≤ d := Nat.le_of_dvd (by omega) hdvd
    omega
  have hcast : (d : ℚ_[2]) = (2 : ℚ_[2]) ^ v * (m : ℚ_[2]) := by
    exact_mod_cast hmul.symm
  have hm_norm : ‖(m : ℚ_[2])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff]
    exact (Nat.prime_two.coprime_iff_not_dvd).mpr hm_odd
  have hpow : (2 : ℚ_[2]) ^ (d - 1) = (2 : ℚ_[2]) ^ (d - 1 - v) * (2 : ℚ_[2]) ^ v := by
    rw [← pow_add, Nat.sub_add_cancel hv_le]
  rw [hcast, hpow, div_eq_mul_inv, mul_inv, ← mul_assoc,
    mul_assoc ((2 : ℚ_[2]) ^ (d - 1 - v)), mul_inv_cancel₀ (pow_ne_zero v (by norm_num)), mul_one]
  rw [norm_mul, norm_pow, norm_inv, hm_norm, inv_one, mul_one, norm_two_padic]
  exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma exists_lift_henniartLog (u : ℤ_[2]ˣ) :
    ∃ L : PowerSeries ℤ_[2],
      L.map PadicInt.Coe.ringHom =
        henniartLog ((binaryLift (u : ℤ_[2])).map PadicInt.Coe.ringHom) := by
  let f₀ : PowerSeries ℤ_[2] := binaryLift (u : ℤ_[2])
  let e₀ : PowerSeries ℤ_[2] := expand 2 (by decide) f₀
  have hf₀ : constantCoeff f₀ = 1 := by
    simp [f₀, binaryLift, digit_zero_unit u]
  have he₀ : constantCoeff e₀ = 1 := by
    rw [constantCoeff_expand, hf₀]
  have hdiv2 : ∀ m : ℕ, (2 : ℤ_[2]) ∣ coeff m (f₀ ^ 2 - e₀) := by
    intro m
    rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by norm_num, ← Ideal.mem_span_singleton,
      ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
      map_sub, map_sub]
    have hcoeff_sq : PadicInt.toZMod (coeff m (f₀ ^ 2)) =
        if 2 ∣ m then PadicInt.toZMod (coeff (m / 2) f₀) else 0 := by
      rw [sq, coeff_mul, map_sum]
      let g : ℕ → ZMod 2 := fun i ↦ PadicInt.toZMod (coeff i f₀)
      have hterm : ∀ p : ℕ × ℕ, PadicInt.toZMod (coeff p.1 f₀ * coeff p.2 f₀) = g p.1 * g p.2 :=
        fun p ↦ map_mul _ _ _
      simp_rw [hterm]
      have hsplit : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, g p.1 * g p.2 =
          (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (fun p ↦ p.1 = p.2), g p.1 * g p.2) +
          (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (fun p ↦ p.1 ≠ p.2), g p.1 * g p.2) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.HasAntidiagonal.antidiagonal m) (fun p ↦ p.1 = p.2)]
      have hoff : (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (fun p ↦ p.1 ≠ p.2), g p.1 * g p.2) = 0 := by
        have hlt_gt : (Finset.HasAntidiagonal.antidiagonal m).filter (fun p ↦ p.1 ≠ p.2) =
            (Finset.HasAntidiagonal.antidiagonal m).filter (fun p ↦ p.1 < p.2) ∪
            (Finset.HasAntidiagonal.antidiagonal m).filter (fun p ↦ p.2 < p.1) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨h1, h2⟩
            rcases lt_or_gt_of_ne h2 with h | h
            · exact Or.inl ⟨h1, h⟩
            · exact Or.inr ⟨h1, h⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, h2.ne⟩
            · exact ⟨h1, h2.ne'⟩
        have hdisj : Disjoint ((Finset.HasAntidiagonal.antidiagonal m).filter (fun p ↦ p.1 < p.2))
            ((Finset.HasAntidiagonal.antidiagonal m).filter (fun p ↦ p.2 < p.1)) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter] at hp1 hp2
          omega
        rw [hlt_gt, Finset.sum_union hdisj]
        have hbij : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (fun p ↦ p.1 < p.2), g p.1 * g p.2 =
            ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (fun p ↦ p.2 < p.1), g p.1 * g p.2 := by
          refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
            omega
          · intro p₁ _ p₂ _ h
            ext <;> simp_all
          · intro p hp
            refine ⟨(p.2, p.1), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
            omega
          · intro p _
            exact mul_comm _ _
        rw [← hbij, ← two_mul]
        have h2 : (2 : ZMod 2) = 0 := rfl
        rw [h2, zero_mul]
      rw [hsplit, hoff, add_zero]
      by_cases hm : 2 ∣ m
      · obtain ⟨k, rfl⟩ := hm
        have hfil : (Finset.HasAntidiagonal.antidiagonal (2 * k)).filter (fun p ↦ p.1 = p.2) = {(k, k)} := by
          ext p
          simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton, Prod.ext_iff]
          omega
        rw [hfil, Finset.sum_singleton, if_pos ⟨k, rfl⟩, Nat.mul_div_right k (by decide)]
        have hg_sq : g k * g k = g k := by
          have hd : digit (u : ℤ_[2]) k < 2 := digit_lt_two _ k
          have hgk : g k = ((digit (u : ℤ_[2]) k : ℕ) : ZMod 2) := by
            simp [g, f₀, binaryLift]
          rw [hgk]
          interval_cases digit (u : ℤ_[2]) k <;> simp
        exact hg_sq
      · have hfil : (Finset.HasAntidiagonal.antidiagonal m).filter (fun p ↦ p.1 = p.2) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p hp
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          intro heq
          apply hm
          exact ⟨p.1, by omega⟩
        rw [hfil, Finset.sum_empty, if_neg hm]
    have hcoeff_e : PadicInt.toZMod (coeff m e₀) =
        if 2 ∣ m then PadicInt.toZMod (coeff (m / 2) f₀) else 0 := by
      rw [show e₀ = expand 2 (by decide) f₀ from rfl]
      by_cases hm : 2 ∣ m
      · obtain ⟨k, rfl⟩ := hm
        rw [coeff_expand_mul 2 (by decide) f₀ k, if_pos ⟨k, rfl⟩, Nat.mul_div_right k (by decide)]
      · rw [coeff_expand_of_not_dvd 2 (by decide) f₀ hm, map_zero, if_neg hm]
    rw [hcoeff_sq, hcoeff_e, sub_self]
  let g₀ : PowerSeries ℤ_[2] := mk fun m ↦ Classical.choose (hdiv2 m)
  have hg₀ : f₀ ^ 2 - e₀ = 2 * g₀ := by
    ext m
    rw [two_eq_C, coeff_C_mul]
    dsimp [g₀]
    rw [coeff_mk]
    exact Classical.choose_spec (hdiv2 m)
  let r₀ : PowerSeries ℤ_[2] := g₀ * invOfUnit e₀ 1
  have hr₀_eq : f₀ ^ 2 * invOfUnit e₀ 1 - 1 = 2 * r₀ := by
    calc f₀ ^ 2 * invOfUnit e₀ 1 - 1
        = (f₀ ^ 2 - e₀) * invOfUnit e₀ 1 := by
          rw [sub_mul, mul_invOfUnit e₀ 1 (by simp [he₀])]
      _ = (2 * g₀) * invOfUnit e₀ 1 := by rw [hg₀]
      _ = 2 * r₀ := by simp only [r₀, mul_assoc]
  have hr₀_const : constantCoeff r₀ = 0 := by
    have h := congrArg constantCoeff hr₀_eq
    have heinv : constantCoeff (invOfUnit e₀ 1) = 1 := by
      have h1 := congrArg constantCoeff (mul_invOfUnit e₀ 1 (by simp [he₀]))
      rw [map_mul, he₀, one_mul, map_one] at h1
      exact h1
    rw [map_sub, map_mul, map_pow, hf₀, one_pow, one_mul, heinv, map_one, sub_self,
      map_mul, two_eq_C, constantCoeff_C, ← mul_zero (2 : ℤ_[2])] at h
    have h2 : (2 : ℤ_[2]) ≠ 0 := by norm_num
    exact mul_left_cancel₀ h2 h.symm
  let φ : PowerSeries ℤ_[2] →+* PowerSeries ℚ_[2] := PowerSeries.map PadicInt.Coe.ringHom
  let f := φ f₀
  have hmap_inv : φ (invOfUnit e₀ 1) = invOfUnit (expand 2 (by decide) f) 1 := by
    have he_map : φ e₀ = expand 2 (by decide) f := by
      simp [e₀, f, φ, map_expand]
    have hmul1 : φ e₀ * φ (invOfUnit e₀ 1) = 1 := by
      rw [← map_mul, mul_invOfUnit e₀ 1 (by simp [he₀]), map_one]
    have hce : constantCoeff (expand 2 (by decide) f) = 1 := by
      rw [← he_map, ← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
        he₀, map_one]
    rw [← he_map, invOfUnit_eq' (φ e₀) 1 (by simp [he_map, hce]), eq_inv_iff_mul_eq_one (by simp [he_map, hce]),
      mul_comm, hmul1]
  have hmap_q : f ^ 2 * invOfUnit (expand 2 (by decide) f) 1 - 1 = C 2 * φ r₀ := by
    have h := congrArg φ hr₀_eq
    rw [map_sub, map_mul, map_pow, map_one, hmap_inv, map_mul, two_eq_C, map_C,
      show PadicInt.Coe.ringHom (2 : ℤ_[2]) = (2 : ℚ_[2]) from map_ofNat _ 2] at h
    exact h
  have hnorm_le : ∀ n : ℕ, ‖coeff n (henniartLog f)‖ ≤ 1 := by
    intro n
    unfold henniartLog
    rw [logOf_eq, hmap_q]
    have hc_b : constantCoeff (C (2 : ℚ_[2]) * φ r₀) = 0 := by
      rw [map_mul, constantCoeff_C, ← coeff_zero_eq_constantCoeff, coeff_map,
        coeff_zero_eq_constantCoeff, hr₀_const, map_zero, mul_zero]
    have hsub : HasSubst (C (2 : ℚ_[2]) * φ r₀) := HasSubst.of_constantCoeff_zero' hc_b
    rw [coeff_C_mul, coeff_subst' hsub (log ℚ_[2]) n]
    have hfin : finsum (fun d : ℕ ↦ coeff d (log ℚ_[2]) • coeff n ((C (2 : ℚ_[2]) * φ r₀) ^ d)) =
        ∑ d ∈ Finset.Icc 1 n, coeff d (log ℚ_[2]) * coeff n ((C (2 : ℚ_[2]) * φ r₀) ^ d) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc 1 n)]
      · refine Finset.sum_congr rfl fun d _ ↦ rfl
      · intro d hd
        rw [Function.mem_support] at hd
        rw [Finset.mem_coe, Finset.mem_Icc]
        constructor
        · by_contra h0
          have hd0 : d = 0 := by omega
          subst hd0
          simp [constantCoeff_log] at hd
        · by_contra hgt
          have hlt : n < d := by omega
          rw [coeff_pow_eq_zero_of_lt hc_b hlt, smul_zero] at hd
          exact hd rfl
    rw [hfin, Finset.mul_sum]
    refine padic_norm_sum_le_one (Finset.Icc 1 n) _ fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    have hcoeff_log : coeff d (log ℚ_[2]) = (-1 : ℚ_[2]) ^ (d - 1) / (d : ℚ_[2]) := by
      rw [coeff_log]
      have hd0 : d ≠ 0 := by omega
      rw [if_neg hd0, map_div₀, map_pow, map_neg, map_one, map_natCast]
      rw [show d + 1 = (d - 1) + 2 by omega, pow_add, neg_one_sq, mul_one]
    have hcoeff_pow : coeff n ((C (2 : ℚ_[2]) * φ r₀) ^ d) =
        (2 : ℚ_[2]) ^ d * ((coeff n (r₀ ^ d) : ℤ_[2]) : ℚ_[2]) := by
      rw [mul_pow, ← map_pow C 2 d, coeff_C_mul, ← map_pow φ r₀ d, coeff_map]
      rfl
    rw [hcoeff_log, hcoeff_pow]
    have hterm : (1 / 2 : ℚ_[2]) * (((-1 : ℚ_[2]) ^ (d - 1) / (d : ℚ_[2])) *
        ((2 : ℚ_[2]) ^ d * ((coeff n (r₀ ^ d) : ℤ_[2]) : ℚ_[2]))) =
        (-1 : ℚ_[2]) ^ (d - 1) * ((2 : ℚ_[2]) ^ (d - 1) / (d : ℚ_[2])) *
        ((coeff n (r₀ ^ d) : ℤ_[2]) : ℚ_[2]) := by
      have h2d : (2 : ℚ_[2]) ^ d = 2 * (2 : ℚ_[2]) ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hd.1]
      rw [h2d]
      ring
    rw [hterm, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc ‖(2 : ℚ_[2]) ^ (d - 1) / (d : ℚ_[2])‖ * ‖((coeff n (r₀ ^ d) : ℤ_[2]) : ℚ_[2])‖
        ≤ 1 * 1 := by
          gcongr
          · exact norm_two_pow_div_nat_le_one d hd.1
          · exact PadicInt.norm_le_one _
      _ = 1 := one_mul 1
  let c : ℕ → ℤ_[2] := fun n ↦ (⟨coeff n (henniartLog f), hnorm_le n⟩ : PadicInt 2)
  let L : PowerSeries ℤ_[2] := mk c
  refine ⟨L, ?_⟩
  ext n
  rw [coeff_map]
  change PadicInt.Coe.ringHom (coeff n L) = coeff n (henniartLog f)
  dsimp [L]
  rw [coeff_mk]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_475177.main := by
  refine ⟨part1, part2, part3, part4, part5, part6, part7, fun u ↦ ?_⟩
  dsimp only
  let f := (binaryLift (u : ℤ_[2])).map PadicInt.Coe.ringHom
  let a := digit (u : ℤ_[2]) 1
  let b := digit (u : ℤ_[2]) 2
  have ha_lt : a < 2 := digit_lt_two (u : ℤ_[2]) 1
  have hb_lt : b < 2 := digit_lt_two (u : ℤ_[2]) 2
  have hd0 : digit (u : ℤ_[2]) 0 = 1 := digit_zero_unit u
  have hf_const : constantCoeff f = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, binaryLift, coeff_mk, hd0]
    exact map_one _
  have hf1 : coeff 1 f = (a : ℚ_[2]) := by
    rw [coeff_map, binaryLift, coeff_mk]
    exact map_natCast _ _
  have hf2 : coeff 2 f = (b : ℚ_[2]) := by
    rw [coeff_map, binaryLift, coeff_mk]
    exact map_natCast _ _
  refine ⟨digit_lt_two (u : ℤ_[2]), hasSum_digit (u : ℤ_[2]),
    henniartLog_eq hf_const, ?_, ?_⟩
  · rw [residueAtOrigin_henniartLog f hf_const, hf1]
  · obtain ⟨L, hL⟩ := exists_lift_henniartLog u
    have hinj : Function.Injective (PadicInt.Coe.ringHom (p := 2)) := Subtype.coe_injective
    have hL_const : constantCoeff L = 0 := by
      apply hinj
      have h := congrArg (coeff 0) hL
      rw [coeff_map, coeff_zero_eq_constantCoeff, coeff_zero_eq_constantCoeff] at h
      rw [h, henniartLog_eq hf_const, map_sub, map_mul,
        constantCoeff_expand, constantCoeff_logOf hf_const]
      simp
    have h7 := part7 L hL_const
    have hL2_rat : PadicInt.Coe.ringHom (coeff 2 L) = (b : ℚ_[2]) - (a : ℚ_[2]) := by
      have h := congrArg (coeff 2) hL
      rw [coeff_map] at h
      have hexp2 : coeff 2 (expand 2 (by decide) (logOf f)) = coeff 1 (logOf f) :=
        coeff_expand_mul 2 (by decide) (logOf f) 1
      rw [h, henniartLog_eq hf_const, map_sub, coeff_C_mul, hexp2,
        coeff_two_logOf hf_const, coeff_one_logOf hf_const, hf1, hf2]
      interval_cases a <;> norm_num <;> ring
    have hL2 : coeff 2 L = (b : ℤ_[2]) - (a : ℤ_[2]) := by
      apply hinj
      rw [hL2_rat, map_sub, map_natCast, map_natCast]
    have hint_zmod : PadicInt.toZMod (integralResidue L) = (a : ZMod 2) + b := by
      rw [h7.2.2, hL2, map_sub, map_natCast, map_natCast]
      have hneg : ∀ x y : ZMod 2, y - x = x + y := by decide
      exact hneg _ _
    have hmem4 : (u : ℤ_[2]) - ((u : ℤ_[2]).appr 4 : ℤ_[2]) ∈ Ideal.span {(2 : ℤ_[2]) ^ 4} := by
      simpa using (u : ℤ_[2]).appr_spec 4
    rw [Ideal.mem_span_singleton] at hmem4
    obtain ⟨k, hk⟩ := hmem4
    have happr4 : ((u : ℤ_[2]).appr 4 : ℤ_[2]) =
        1 + 2 * (a : ℤ_[2]) + 4 * (b : ℤ_[2]) + 8 * (digit (u : ℤ_[2]) 3 : ℤ_[2]) := by
      rw [← sum_digit_eq_appr (u : ℤ_[2]) 4]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [hd0]
      simp only [a, b, Nat.cast_one, pow_zero, mul_one, pow_one]
      norm_num
      ring
    have hu_eq : (u : ℤ_[2]) = 1 + 2 * (a : ℤ_[2]) + 4 * (b : ℤ_[2]) +
        8 * ((digit (u : ℤ_[2]) 3 : ℤ_[2]) + 2 * k) := by
      have h := eq_add_of_sub_eq hk
      conv_lhs => rw [h, happr4]
      norm_num
      ring
    let t := (digit (u : ℤ_[2]) 3 : ℤ_[2]) + 2 * k
    have ha_sq : (a : ℤ_[2]) ^ 2 = (a : ℤ_[2]) := by
      interval_cases a <;> norm_num
    let m : ℤ_[2] := (a : ℤ_[2]) * (b : ℤ_[2]) + (b : ℤ_[2]) ^ 2 +
      (1 + 2 * (a : ℤ_[2]) + 4 * (b : ℤ_[2])) * t + 4 * t ^ 2
    let e : ℤ_[2] := (a : ℤ_[2]) + (b : ℤ_[2]) + 2 * m
    have hu_sq : (u : ℤ_[2]) ^ 2 - 1 = 8 * e := by
      have hu' : (u : ℤ_[2]) = 1 + 2 * (a : ℤ_[2]) + 4 * (b : ℤ_[2]) + 8 * t := hu_eq
      rw [hu']
      have hexp : (1 + 2 * (a : ℤ_[2]) + 4 * (b : ℤ_[2]) + 8 * t) ^ 2 - 1 =
          4 * ((a : ℤ_[2]) + (a : ℤ_[2]) ^ 2) + 8 * (b : ℤ_[2]) + 16 * m := by
        simp only [m]
        ring
      rw [hexp, ha_sq]
      simp only [e]
      ring
    have he_rat : (e : ℚ_[2]) = (((u : ℤ_[2]) : ℚ_[2]) ^ 2 - 1) / 8 := by
      have h := congrArg (PadicInt.Coe.ringHom) hu_sq
      simp only [map_sub, map_pow, map_one, map_mul, map_ofNat] at h
      change ((u : ℤ_[2]) : ℚ_[2]) ^ 2 - 1 = 8 * (e : ℚ_[2]) at h
      rw [eq_div_iff (by norm_num : (8 : ℚ_[2]) ≠ 0)]
      linear_combination -h
    have he_zmod : PadicInt.toZMod e = (a : ZMod 2) + b := by
      simp only [e, map_add, map_mul, map_natCast, toZMod_two, zero_mul, add_zero]
    refine ⟨L, e, hL, he_rat, h7.2.1, hint_zmod, ?_, ?_⟩
    · rw [hint_zmod, he_zmod]
    · rw [hint_zmod, he_zmod]

end
