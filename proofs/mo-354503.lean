import OMAStatements.S_mo_354503
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-354503`: Lower bound for the divisor-moment Euler product

For `0 < a < 1`, set `α = 2 ^ a ∈ (1, 2)`. By the binomial series
`Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero`, for every prime `p` (with
`x = p⁻¹ ∈ (0, 1/2]`) we have `(1 - x) ^ (-α) = ∑' k, Ring.multichoose α k * x ^ k`.
The coefficients satisfy `b 0 = 1 = (0 + 1) ^ a`, `b 1 = α = (1 + 1) ^ a`, and
`b (k + 1) = ((α + k) / (k + 1)) * b k`. By strict concavity of `t ↦ t ^ a` on `[0, ∞)`
(`Real.strictConcaveOn_rpow`), for every `k ≥ 1` the secant bound on `[1, 2]` gives
`(α + k) / (k + 1) = 1 + (α - 1) / (k + 1) < (1 + 1 / (k + 1)) ^ a = (k + 2) ^ a / (k + 1) ^ a`.
Induction therefore shows `0 < b k ≤ (k + 1) ^ a` for all `k` and `b k < (k + 1) ^ a` for
all `k ≥ 2`.

Consequently, for every prime `p`:
1. `eulerFactor a p > 1`, because the `k = 2` term gives strict inequality between the series.
2. `0 < eulerFactor a p - 1 ≤ 24 / p ^ 2`, since the `k = 0, 1` terms cancel and the remaining
   tail is dominated by `∑' m, 6 * x ^ 2 * (3 / 4) ^ m = 24 / p ^ 2`.

Thus `0 < Real.log (eulerFactor a p) ≤ 24 / p ^ 2` is summable over `Nat.Primes`, giving
`Multipliable (eulerFactor a)` via `Real.multipliable_of_summable_log` and
`1 < ∏' p, eulerFactor a p` via `Real.rexp_tsum_eq_tprod`, hence
`(Real.Gamma (2 ^ a))⁻¹ < divisorMomentConstant a`.
-/

private lemma multichoose_succ_real (r : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Ring.multichoose r (k + 1) = (r + (k : ℝ)) * Ring.multichoose r k := by
  have hk_fac : ((k.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h1 : ((k + 1).factorial : ℝ) * Ring.multichoose r (k + 1) =
      (ascPochhammer ℕ (k + 1)).smeval r := by
    rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer]
  have h2 : (k.factorial : ℝ) * Ring.multichoose r k = (ascPochhammer ℕ k).smeval r := by
    rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer]
  have h3 : (ascPochhammer ℕ (k + 1)).smeval r =
      (ascPochhammer ℕ k).smeval r * (r + (k : ℝ)) := by
    rw [ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
      Polynomial.smeval_X, pow_one, Polynomial.smeval_natCast, pow_zero, nsmul_eq_mul, mul_one]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1
  rw [h3, ← h2] at h1
  apply mul_left_cancel₀ hk_fac
  calc
    (k.factorial : ℝ) * (((k : ℝ) + 1) * Ring.multichoose r (k + 1))
      = ((k : ℝ) + 1) * (k.factorial : ℝ) * Ring.multichoose r (k + 1) := by ring
    _ = (k.factorial : ℝ) * Ring.multichoose r k * (r + (k : ℝ)) := h1
    _ = (k.factorial : ℝ) * ((r + (k : ℝ)) * Ring.multichoose r k) := by ring

private lemma multichoose_pos_real {r : ℝ} (hr : 0 < r) (k : ℕ) :
    0 < Ring.multichoose r k := by
  induction k with
  | zero =>
    rw [Ring.multichoose_zero_right]
    norm_num
  | succ k ih =>
    have hrec := multichoose_succ_real r k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hrk : (0 : ℝ) < r + (k : ℝ) := by positivity
    have hprod : 0 < ((k : ℝ) + 1) * Ring.multichoose r (k + 1) := by
      rw [hrec]
      exact mul_pos hrk ih
    exact pos_of_mul_pos_right hprod hk1.le

private lemma one_add_mul_lt_one_add_rpow {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    1 + ((2 : ℝ) ^ a - 1) * x < (1 + x) ^ a := by
  have hconc := (Real.strictConcaveOn_rpow ha0 ha1).2
    (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
    (show (2 : ℝ) ∈ Set.Ici (0 : ℝ) by norm_num)
    (by norm_num : (1 : ℝ) ≠ 2)
    (sub_pos.mpr hx1) hx0 (sub_add_cancel 1 x)
  simp only [smul_eq_mul, Real.one_rpow] at hconc
  have hlhs : (1 - x) * 1 + x * (2 : ℝ) ^ a = 1 + ((2 : ℝ) ^ a - 1) * x := by ring
  have hrhs : (1 - x) * 1 + x * 2 = 1 + x := by ring
  rw [hlhs, hrhs] at hconc
  exact hconc

private lemma multichoose_le_and_lt {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (∀ k : ℕ, Ring.multichoose ((2 : ℝ) ^ a) k ≤ ((k : ℝ) + 1) ^ a) ∧
    (∀ k : ℕ, 2 ≤ k → Ring.multichoose ((2 : ℝ) ^ a) k < ((k : ℝ) + 1) ^ a) := by
  let α : ℝ := (2 : ℝ) ^ a
  have hle : ∀ k : ℕ, Ring.multichoose α k ≤ ((k : ℝ) + 1) ^ a := by
    intro k
    induction k with
    | zero =>
      rw [Ring.multichoose_zero_right, Nat.cast_zero, zero_add, Real.one_rpow]
    | succ k ih =>
      cases k with
      | zero =>
        rw [Ring.multichoose_one_right, Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num]
      | succ k =>
        let m : ℕ := k + 1
        have hm1 : (1 : ℕ) ≤ m := Nat.succ_le_succ (Nat.zero_le k)
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hm_gt1 : (1 : ℝ) < (m : ℝ) + 1 := by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          linarith
        have hx0 : 0 < ((m : ℝ) + 1)⁻¹ := inv_pos.mpr hm_pos
        have hx1 : ((m : ℝ) + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hm_gt1
        have hsec : 1 + (α - 1) * ((m : ℝ) + 1)⁻¹ < (1 + ((m : ℝ) + 1)⁻¹) ^ a :=
          one_add_mul_lt_one_add_rpow ha0 ha1 hx0 hx1
        have hsec_lhs : 1 + (α - 1) * ((m : ℝ) + 1)⁻¹ = (α + (m : ℝ)) / ((m : ℝ) + 1) := by
          field_simp [hm_pos.ne']
          ring
        have hsec_rhs : 1 + ((m : ℝ) + 1)⁻¹ = ((m : ℝ) + 2) / ((m : ℝ) + 1) := by
          field_simp [hm_pos.ne']
          ring
        rw [hsec_lhs, hsec_rhs, Real.div_rpow (by positivity) hm_pos.le] at hsec
        have hrec := multichoose_succ_real α m
        have hbm1 : Ring.multichoose α (m + 1) =
            ((α + (m : ℝ)) / ((m : ℝ) + 1)) * Ring.multichoose α m := by
          field_simp [hm_pos.ne']
          linarith
        have hratio_pos : 0 < (α + (m : ℝ)) / ((m : ℝ) + 1) := by positivity
        have hmpow_pos : 0 < ((m : ℝ) + 1) ^ a := by positivity
        have hlt : Ring.multichoose α (m + 1) < ((m : ℝ) + 2) ^ a := by
          calc
            Ring.multichoose α (m + 1)
              = ((α + (m : ℝ)) / ((m : ℝ) + 1)) * Ring.multichoose α m := hbm1
            _ ≤ ((α + (m : ℝ)) / ((m : ℝ) + 1)) * ((m : ℝ) + 1) ^ a :=
              mul_le_mul_of_nonneg_left ih hratio_pos.le
            _ < (((m : ℝ) + 2) ^ a / ((m : ℝ) + 1) ^ a) * ((m : ℝ) + 1) ^ a :=
              mul_lt_mul_of_pos_right hsec hmpow_pos
            _ = ((m : ℝ) + 2) ^ a := div_mul_cancel₀ _ hmpow_pos.ne'
        have hcast : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by
          push_cast
          ring
        exact le_of_lt (hcast.symm ▸ hlt)
  refine ⟨hle, ?_⟩
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  let n : ℕ := m + 1
  have hn1 : (1 : ℕ) ≤ n := Nat.succ_le_succ (Nat.zero_le m)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn_gt1 : (1 : ℝ) < (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hsec : 1 + (α - 1) * ((n : ℝ) + 1)⁻¹ < (1 + ((n : ℝ) + 1)⁻¹) ^ a :=
    one_add_mul_lt_one_add_rpow ha0 ha1 (inv_pos.mpr hn_pos) (inv_lt_one_of_one_lt₀ hn_gt1)
  have hsec_lhs : 1 + (α - 1) * ((n : ℝ) + 1)⁻¹ = (α + (n : ℝ)) / ((n : ℝ) + 1) := by
    field_simp [hn_pos.ne']
    ring
  have hsec_rhs : 1 + ((n : ℝ) + 1)⁻¹ = ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
    field_simp [hn_pos.ne']
    ring
  rw [hsec_lhs, hsec_rhs, Real.div_rpow (by positivity) hn_pos.le] at hsec
  have hrec := multichoose_succ_real α n
  have hbn1 : Ring.multichoose α (n + 1) =
      ((α + (n : ℝ)) / ((n : ℝ) + 1)) * Ring.multichoose α n := by
    field_simp [hn_pos.ne']
    linarith
  have hratio_pos : 0 < (α + (n : ℝ)) / ((n : ℝ) + 1) := by positivity
  have hnpow_pos : 0 < ((n : ℝ) + 1) ^ a := by positivity
  have hlt : Ring.multichoose α (n + 1) < ((n : ℝ) + 2) ^ a := by
    calc
      Ring.multichoose α (n + 1)
        = ((α + (n : ℝ)) / ((n : ℝ) + 1)) * Ring.multichoose α n := hbn1
      _ ≤ ((α + (n : ℝ)) / ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ a :=
        mul_le_mul_of_nonneg_left (hle n) hratio_pos.le
      _ < (((n : ℝ) + 2) ^ a / ((n : ℝ) + 1) ^ a) * ((n : ℝ) + 1) ^ a :=
        mul_lt_mul_of_pos_right hsec hnpow_pos
      _ = ((n : ℝ) + 2) ^ a := div_mul_cancel₀ _ hnpow_pos.ne'
  have hcast : (((m + 2 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by
    dsimp only [n]
    push_cast
    ring
  rw [hcast]
  exact hlt

private lemma nat_add_one_le_two_mul_three_halves_pow (k : ℕ) :
    ((k : ℝ) + 1) ≤ 2 * (3 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hpow : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    linarith

private lemma eulerFactor_bounds {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (p : Nat.Primes) :
    1 < OMA.S_mo_354503.eulerFactor a p ∧
    OMA.S_mo_354503.eulerFactor a p - 1 ≤ 24 / ((p : ℕ) : ℝ) ^ 2 := by
  let α : ℝ := (2 : ℝ) ^ a
  let x : ℝ := ((p : ℕ) : ℝ)⁻¹
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
  have hx_pos : 0 < x := inv_pos.mpr hp_pos
  have hx_le_half : x ≤ 1 / 2 := by
    dsimp only [x]
    rw [one_div]
    exact inv_anti₀ (by norm_num) hp2
  have hx_lt1 : x < 1 := by linarith
  have h1mx_pos : 0 < 1 - x := by linarith
  have h1mx_pow_pos : 0 < (1 - x) ^ α := Real.rpow_pos_of_pos h1mx_pos α
  have h1mx_pow_le1 : (1 - x) ^ α ≤ 1 :=
    Real.rpow_le_one h1mx_pos.le (by linarith) (by positivity)
  have hx_ball : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact ENNReal.ofReal_lt_one.mpr hx_lt1
  have hB : HasSum (fun k : ℕ => Ring.multichoose α k * x ^ k) (1 / (1 - x) ^ α) := by
    have hps := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero α).hasSum hx_ball
    rw [zero_add] at hps
    refine hps.congr_fun fun k => ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Ring.multichoose_eq]
  have hS_term : ∀ k : ℕ, ((k : ℝ) + 1) ^ a / ((p : ℕ) : ℝ) ^ k = ((k : ℝ) + 1) ^ a * x ^ k := by
    intro k
    dsimp only [x]
    rw [div_eq_mul_inv, inv_pow]
  have hS_dom : ∀ k : ℕ, ((k : ℝ) + 1) ^ a * x ^ k ≤ 2 * (3 / 4 : ℝ) ^ k := by
    intro k
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpow_le : ((k : ℝ) + 1) ^ a ≤ (k : ℝ) + 1 := by
      calc
        ((k : ℝ) + 1) ^ a ≤ ((k : ℝ) + 1) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hk1 ha1.le
        _ = (k : ℝ) + 1 := Real.rpow_one _
    have hxpow : x ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ hx_pos.le hx_le_half k
    calc
      ((k : ℝ) + 1) ^ a * x ^ k ≤ ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k :=
        mul_le_mul hpow_le hxpow (pow_nonneg hx_pos.le k) (by positivity)
      _ ≤ (2 * (3 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (nat_add_one_le_two_mul_three_halves_pow k) (by positivity)
      _ = 2 * ((3 / 2 : ℝ) * (1 / 2 : ℝ)) ^ k := by rw [mul_assoc, ← mul_pow]
      _ = 2 * (3 / 4 : ℝ) ^ k := by norm_num
  have hS_summ : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ a * x ^ k) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hS_dom
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2)
  obtain ⟨hcoeff_le, hcoeff_lt⟩ := multichoose_le_and_lt ha0 ha1
  have hα_pos : 0 < α := by positivity
  have hB_le_S : ∀ k : ℕ, Ring.multichoose α k * x ^ k ≤ ((k : ℝ) + 1) ^ a * x ^ k := fun k =>
    mul_le_mul_of_nonneg_right (hcoeff_le k) (pow_nonneg hx_pos.le k)
  have hB_lt_S2 : Ring.multichoose α 2 * x ^ 2 < ((2 : ℝ) + 1) ^ a * x ^ 2 :=
    mul_lt_mul_of_pos_right (hcoeff_lt 2 (le_refl 2)) (pow_pos hx_pos 2)
  have htsum_lt : 1 / (1 - x) ^ α < ∑' k : ℕ, ((k : ℝ) + 1) ^ a * x ^ k := by
    rw [← hB.tsum_eq]
    exact Summable.tsum_lt_tsum_of_nonneg (i := 2)
      (fun k => mul_nonneg (multichoose_pos_real hα_pos k).le (pow_nonneg hx_pos.le k))
      hB_le_S hB_lt_S2 hS_summ
  have heuler_eq : OMA.S_mo_354503.eulerFactor a p =
      (1 - x) ^ α * ∑' k : ℕ, ((k : ℝ) + 1) ^ a * x ^ k := by
    dsimp only [OMA.S_mo_354503.eulerFactor, x, α]
    congr 1
    exact tsum_congr hS_term
  constructor
  · rw [heuler_eq]
    have hmul := mul_lt_mul_of_pos_left htsum_lt h1mx_pow_pos
    rw [one_div, mul_inv_cancel₀ h1mx_pow_pos.ne'] at hmul
    exact hmul
  · let d : ℕ → ℝ := fun k => (((k : ℝ) + 1) ^ a - Ring.multichoose α k) * x ^ k
    have hd_hasSum : HasSum d ((∑' k : ℕ, ((k : ℝ) + 1) ^ a * x ^ k) - 1 / (1 - x) ^ α) := by
      refine (hS_summ.hasSum.sub hB).congr_fun fun k => ?_
      dsimp only [d]
      ring
    have hd_summ : Summable d := hd_hasSum.summable
    have hd_shift : Summable (fun m : ℕ => d (m + 2)) :=
      hd_summ.comp_injective fun _ _ h => Nat.add_right_cancel h
    have hd0 : d 0 = 0 := by
      dsimp only [d]
      rw [Nat.cast_zero, zero_add, Real.one_rpow, Ring.multichoose_zero_right, sub_self, zero_mul]
    have hd1 : d 1 = 0 := by
      dsimp only [d]
      rw [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, Ring.multichoose_one_right,
        sub_self, zero_mul]
    have hd_tsum_eq : ∑' k : ℕ, d k = ∑' m : ℕ, d (m + 2) := by
      have hsplit := hd_shift.hasSum.sum_range_add
      have hrange2 : ∑ i ∈ Finset.range 2, d i = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
          zero_add, hd0, hd1, add_zero]
      rw [hrange2, zero_add] at hsplit
      exact hsplit.tsum_eq
    have hgeom : HasSum (fun m : ℕ => (6 * x ^ 2) * (3 / 4 : ℝ) ^ m) (24 * x ^ 2) := by
      have h1 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num : (3 / 4 : ℝ) < 1)).mul_left (6 * x ^ 2)
      have hval : 6 * x ^ 2 * (1 - (3 / 4 : ℝ))⁻¹ = 24 * x ^ 2 := by ring
      rwa [hval] at h1
    have hd_tail_le : ∀ m : ℕ, d (m + 2) ≤ (6 * x ^ 2) * (3 / 4 : ℝ) ^ m := by
      intro m
      have hm1 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) (m + 2)]
      have hpow_le : (((m + 2 : ℕ) : ℝ) + 1) ^ a ≤ ((m + 2 : ℕ) : ℝ) + 1 := by
        calc
          (((m + 2 : ℕ) : ℝ) + 1) ^ a ≤ (((m + 2 : ℕ) : ℝ) + 1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 ha1.le
          _ = ((m + 2 : ℕ) : ℝ) + 1 := Real.rpow_one _
      have hsub_le : (((m + 2 : ℕ) : ℝ) + 1) ^ a - Ring.multichoose α (m + 2) ≤
          6 * (3 / 2 : ℝ) ^ m := by
        have hpos_b : 0 ≤ Ring.multichoose α (m + 2) := (multichoose_pos_real hα_pos (m + 2)).le
        have h3m : ((m + 2 : ℕ) : ℝ) + 1 ≤ 3 * ((m : ℝ) + 1) := by
          push_cast
          linarith
        have h2m := nat_add_one_le_two_mul_three_halves_pow m
        linarith
      have hxpow : x ^ (m + 2) ≤ x ^ 2 * (1 / 2 : ℝ) ^ m := by
        rw [pow_add, mul_comm (x ^ m)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx_pos.le hx_le_half m)
          (pow_nonneg hx_pos.le 2)
      dsimp only [d]
      calc
        ((((m + 2 : ℕ) : ℝ) + 1) ^ a - Ring.multichoose α (m + 2)) * x ^ (m + 2)
          ≤ (6 * (3 / 2 : ℝ) ^ m) * (x ^ 2 * (1 / 2 : ℝ) ^ m) :=
            mul_le_mul hsub_le hxpow (pow_nonneg hx_pos.le (m + 2)) (by positivity)
        _ = (6 * x ^ 2) * ((3 / 2 : ℝ) * (1 / 2 : ℝ)) ^ m := by
            rw [mul_pow]
            ring
        _ = (6 * x ^ 2) * (3 / 4 : ℝ) ^ m := by norm_num
    have hd_nonneg : 0 ≤ ∑' k : ℕ, d k := tsum_nonneg fun k =>
      mul_nonneg (sub_nonneg.mpr (hcoeff_le k)) (pow_nonneg hx_pos.le k)
    have hd_le_24 : ∑' k : ℕ, d k ≤ 24 * x ^ 2 := by
      rw [hd_tsum_eq, ← hgeom.tsum_eq]
      exact Summable.tsum_le_tsum hd_tail_le hd_shift hgeom.summable
    have hdiff_eq : OMA.S_mo_354503.eulerFactor a p - 1 = (1 - x) ^ α * ∑' k : ℕ, d k := by
      rw [heuler_eq, hd_hasSum.tsum_eq, mul_sub, one_div, mul_inv_cancel₀ h1mx_pow_pos.ne']
    rw [hdiff_eq]
    calc
      (1 - x) ^ α * ∑' k : ℕ, d k ≤ 1 * (24 * x ^ 2) :=
        mul_le_mul h1mx_pow_le1 hd_le_24 hd_nonneg zero_le_one
      _ = 24 / ((p : ℕ) : ℝ) ^ 2 := by
        dsimp only [x]
        rw [one_mul, inv_pow, div_eq_mul_inv]

theorem OMA.solution : type_of% @OMA.S_mo_354503.main := by
  intro a ha0 ha1
  have hgt1 : ∀ p : Nat.Primes, 1 < OMA.S_mo_354503.eulerFactor a p := fun p =>
    (eulerFactor_bounds ha0 ha1 p).1
  have hpos : ∀ p : Nat.Primes, 0 < OMA.S_mo_354503.eulerFactor a p := fun p =>
    lt_trans zero_lt_one (hgt1 p)
  have hlog_pos : ∀ p : Nat.Primes, 0 < Real.log (OMA.S_mo_354503.eulerFactor a p) := fun p =>
    Real.log_pos (hgt1 p)
  have hlog_le : ∀ p : Nat.Primes,
      Real.log (OMA.S_mo_354503.eulerFactor a p) ≤ 24 / ((p : ℕ) : ℝ) ^ 2 := fun p =>
    (Real.log_le_sub_one_of_pos (hpos p)).trans (eulerFactor_bounds ha0 ha1 p).2
  have hdom_summ : Summable (fun p : Nat.Primes => 24 / ((p : ℕ) : ℝ) ^ 2) := by
    have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr one_lt_two
    have hprime : Summable (fun p : Nat.Primes => (((p : ℕ) : ℝ) ^ 2)⁻¹) :=
      hnat.comp_injective Subtype.val_injective
    simpa only [div_eq_mul_inv] using hprime.mul_left 24
  have hlog_summ : Summable (fun p : Nat.Primes => Real.log (OMA.S_mo_354503.eulerFactor a p)) :=
    Summable.of_nonneg_of_le (fun p => (hlog_pos p).le) hlog_le hdom_summ
  refine ⟨Real.multipliable_of_summable_log hpos hlog_summ, ?_⟩
  have hp2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  have htsum_pos : 0 < ∑' p : Nat.Primes, Real.log (OMA.S_mo_354503.eulerFactor a p) :=
    lt_of_lt_of_le (hlog_pos hp2) (hlog_summ.le_tsum hp2 fun p _ => (hlog_pos p).le)
  have htprod_gt1 : 1 < ∏' p : Nat.Primes, OMA.S_mo_354503.eulerFactor a p := by
    rw [← Real.rexp_tsum_eq_tprod hpos hlog_summ]
    exact Real.one_lt_exp_iff.mpr htsum_pos
  have hgamma_pos : 0 < (Real.Gamma ((2 : ℝ) ^ a))⁻¹ :=
    inv_pos.mpr (Real.Gamma_pos_of_pos (by positivity))
  dsimp only [OMA.S_mo_354503.divisorMomentConstant]
  calc
    (Real.Gamma ((2 : ℝ) ^ a))⁻¹ = (Real.Gamma ((2 : ℝ) ^ a))⁻¹ * 1 := (mul_one _).symm
    _ < (Real.Gamma ((2 : ℝ) ^ a))⁻¹ * ∏' p : Nat.Primes, OMA.S_mo_354503.eulerFactor a p :=
      mul_lt_mul_of_pos_left htprod_gt1 hgamma_pos
