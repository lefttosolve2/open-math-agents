import OMAStatements.S_mo_418037
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter MeasureTheory Finset
open scoped BigOperators Topology

namespace OMA.S_mo_418037

private theorem sum_powers_reverse (a : ℝ) (ha : a ≠ 0) (k : ℕ) :
    (∑ j ∈ range k, a ^ (j + 1)) = a ^ k * ∑ j ∈ range k, a⁻¹ ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (∑ j ∈ range (k + 1), a ^ (j + 1)) =
          a * (∑ j ∈ range k, a ^ (j + 1)) + a := by
        rw [sum_range_succ', Finset.mul_sum]
        simp [pow_succ, mul_comm]
      _ = a ^ (k + 1) * ∑ j ∈ range (k + 1), a⁻¹ ^ j := by
        rw [ih, sum_range_succ, pow_succ, inv_pow]
        field_simp

private theorem coefficient_zero (a : ℝ) (r A : ℕ → ℝ) :
    coefficient a r A 0 = 1 := by
  simp [coefficient]

private theorem coefficient_succ {a q : ℝ} {r A : ℕ → ℝ} (ha : 0 < a)
    (hr : ∀ k, 0 < r k) (hA : ∀ k, 0 < A k) (ht : ∀ k, 0 < r k - q + 2)
    (hrec : ∀ k, r (k + 1) = a * (r k - q + 2)) (k : ℕ) :
    coefficient a r A (k + 1) =
      A k ^ (1 / (r k - q + 2)) * coefficient a r A k ^ (r k / (r k - q + 2)) := by
  simp only [coefficient, sum_range_succ]
  rw [Real.rpow_def_of_pos (hA k), Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp, ← Real.exp_add]
  congr 1
  rw [hrec, pow_succ, inv_pow]
  field_simp [ha.ne', (hr k).ne', (ht k).ne']
  ring

private theorem iterate_one_step {a s q : ℝ} {r A x : ℕ → ℝ}
    (ha : 0 < a) (hr : ∀ k, 0 < r k) (hA : ∀ k, 0 < A k)
    (ht : ∀ k, 0 < r k - q + 2) (hrec : ∀ k, r (k + 1) = a * (r k - q + 2))
    (hzero : r 0 = s) (hx : ∀ k, 0 ≤ x k)
    (hstep : ∀ k, x (k + 1) ≤ A k ^ (1 / (r k - q + 2)) * x k ^ (r k / (r k - q + 2)))
    (k : ℕ) : x k ≤ coefficient a r A k * x 0 ^ (a ^ k * s / r k) := by
  induction k with
  | zero =>
    rw [coefficient_zero, ← hzero]
    simp [(hr 0).ne']
  | succ k ih =>
    have hpow : (a ^ k * s / r k) * (r k / (r k - q + 2)) =
        a ^ (k + 1) * s / r (k + 1) := by
      rw [hrec, pow_succ]
      field_simp [ha.ne', (hr k).ne', (ht k).ne']
    calc
      x (k + 1) ≤ A k ^ (1 / (r k - q + 2)) * x k ^ (r k / (r k - q + 2)) :=
        hstep k
      _ ≤ A k ^ (1 / (r k - q + 2)) *
          (coefficient a r A k * x 0 ^ (a ^ k * s / r k)) ^ (r k / (r k - q + 2)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hx k) ih (div_nonneg (hr k).le (ht k).le))
          (Real.rpow_nonneg (hA k).le _)
      _ = coefficient a r A (k + 1) * x 0 ^ (a ^ (k + 1) * s / r (k + 1)) := by
        have hc : 0 ≤ coefficient a r A k := (Real.exp_pos _).le
        rw [Real.mul_rpow hc (Real.rpow_nonneg (hx 0) _),
          ← Real.rpow_mul (hx 0), hpow, coefficient_succ ha hr hA ht hrec]
        ring

private theorem majorant_hasSum {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) (B D : ℝ) :
    HasSum (fun j : ℕ => v ^ j * (B + (j : ℝ) * D))
      (B / (1 - v) + D * (v / (1 - v) ^ 2)) := by
  have hvnorm : ‖v‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hv] using hv'
  have h := ((hasSum_geometric_of_lt_one hv hv').mul_left B).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hvnorm).mul_left D)
  have hfun : (fun j : ℕ => v ^ j * (B + (j : ℝ) * D)) =
      (fun j : ℕ => B * v ^ j + D * ((j : ℝ) * v ^ j)) := by
    funext j
    ring
  rw [hfun, div_eq_mul_inv B]
  exact h

private theorem step_quotient_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (x + 1) ^ 2 / x ≤ (y + 1) ^ 2 / y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans_le hxy
  have hprod : 1 ≤ x * y := by
    calc
      1 = 1 * 1 := by ring
      _ ≤ x * y := mul_le_mul hx (hx.trans hxy) (by norm_num) hx0.le
  apply (div_le_div_iff₀ hx0 hy0).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hprod)]

end OMA.S_mo_418037

open OMA.S_mo_418037

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_418037.main := by
  intro N γ p q α S t₀ nbar s a b d r hN hγ hs hpl hpu hql hqu hα hS ht₀ hnbar
  have hq : q < s := lt_of_lt_of_le hqu (min_le_right _ _)
  have hq2 : 2 < q := by linarith
  have hs2 : 2 < s := hq2.trans hq
  have ha : 1 < a := by change 1 < s / 2; linarith
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  have hs0 : 0 < s := by linarith
  have hsa : s = 2 * a := by dsimp [a]; ring
  have hb : 0 < b := div_pos (mul_pos ha0 (sub_pos.mpr hq2)) ha1
  have hd : 0 < d := div_pos (mul_pos ha0 (sub_pos.mpr hq)) ha1
  have hbs : b + d = s := by
    dsimp only [b, d]
    field_simp [ha1.ne']
    nlinarith only [hsa]
  have hbfix : a * b + a * (2 - q) = b := by
    dsimp only [b]
    field_simp [ha1.ne']
    ring
  have hzero : r 0 = s := rfl
  have hrec (k : ℕ) : r (k + 1) = a * (r k - q + 2) := rfl
  have hclosed (k : ℕ) : r k = b + d * a ^ k := by
    induction k with
    | zero => simpa [hzero] using hbs.symm
    | succ k ih =>
      rw [hrec, ih, pow_succ]
      nlinarith only [hbfix]
  have hpow (k : ℕ) : 0 < a ^ k := pow_pos ha0 k
  have hone (k : ℕ) : 1 ≤ a ^ k := one_le_pow₀ ha.le
  have hrlo (k : ℕ) : s ≤ r k := by
    rw [hclosed, ← hbs]
    linarith only [mul_le_mul_of_nonneg_left (hone k) hd.le]
  have hr (k : ℕ) : 0 < r k := hs0.trans_le (hrlo k)
  have hrup (k : ℕ) : r k ≤ s * a ^ k := by
    rw [hclosed, ← hbs]
    nlinarith only [mul_le_mul_of_nonneg_left (hone k) hb.le]
  have ht (k : ℕ) : 0 < r k - q + 2 := by linarith [hrlo k]
  have hmono : StrictMono r := by
    apply strictMono_nat_of_lt_succ
    intro k
    rw [hclosed k, hclosed (k + 1), pow_succ]
    nlinarith only [mul_pos (mul_pos hd (hpow k)) ha1]
  have hrTop : Tendsto r atTop atTop := by
    apply tendsto_atTop_mono (fun k => ?_)
      ((tendsto_pow_atTop_atTop_of_one_lt ha).const_mul_atTop hd)
    rw [hclosed]
    linarith
  have hinv0 : 0 < a⁻¹ := inv_pos.mpr ha0
  have hinv1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have hOneInv : 0 < 1 - a⁻¹ := sub_pos.mpr hinv1
  have hscale (k : ℕ) : r k / a ^ k = b * a⁻¹ ^ k + d := by
    rw [hclosed, inv_pow]
    field_simp [(hpow k).ne']
  have hscaleLo (k : ℕ) : d ≤ r k / a ^ k := by
    rw [hscale]
    exact le_add_of_nonneg_left (mul_nonneg hb.le (pow_nonneg hinv0.le _))
  have hscaleTop : Tendsto (fun k : ℕ => r k / a ^ k) atTop (𝓝 d) := by
    simp_rw [hscale]
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hinv0.le hinv1).const_mul b).add
      (tendsto_const_nhds (x := d))
  have hratio (k : ℕ) : a ^ k * s / r k = s / (r k / a ^ k) := by
    field_simp [(hpow k).ne', (hr k).ne']
  have hratioTop : Tendsto (fun k : ℕ => a ^ k * s / r k) atTop (𝓝 (s / d)) := by
    simp_rw [hratio]
    exact tendsto_const_nhds.div hscaleTop hd.ne'
  have hratioLe (k : ℕ) : a ^ k * s / r k ≤ s / d := by
    rw [hratio]
    exact div_le_div_of_nonneg_left hs0.le hd (hscaleLo k)
  have hb' : (2 - q) * a / (1 - a) = b := by
    dsimp only [b]
    field_simp [ha1.ne', show 1 - a ≠ 0 by linarith]
    ring
  have hfactor (k : ℕ) : (2 - q) * a * ((1 - a ^ k) / (1 - a)) = b * (1 - a ^ k) := by
    rw [← hb']
    ring
  have hcorrect (k : ℕ) :
      r k = a ^ k * s + (2 - q) * a * ((1 - a ^ k) / (1 - a)) := by
    rw [hfactor, hclosed, ← hbs]
    ring
  refine ⟨hclosed, hcorrect, ?_, ?_, ?_, hmono, hrTop, ?_, hratioTop, ?_⟩
  · intro k heq
    rw [hcorrect (k + 1), hfactor (k + 1), hfactor k, pow_succ] at heq
    nlinarith only [heq, mul_pos (mul_pos hb (hpow k)) ha1]
  · intro k
    rw [hrec, hsa]
    have hqne : 2 - q ≠ 0 := by linarith
    constructor
    · intro h
      field_simp [hqne] at h
      linear_combination h
    · intro h
      field_simp [hqne]
      linear_combination h
  · rw [hzero]
    linarith
  · intro k
    have hrs : 1 ≤ r (k + 1) := by linarith [hrlo (k + 1)]
    have hrpow : r (k + 1) ≤ (r (k + 1)) ^ (k + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_left (hr (k + 1)).le (one_le_pow₀ hrs)
    calc
      _ ≤ a ^ (k + 1) * (s - q) / r (k + 1) :=
        div_le_div_of_nonneg_left (mul_nonneg (hpow _).le (sub_nonneg.mpr hq.le))
          (hr _) hrpow
      _ < _ := div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left (by linarith) (hpow _)) (hr _)
  intro n hn A W C K L U Cn
  have hn0 : 0 < n := hnbar.trans_le ((le_max_right _ _).trans hn.le)
  have hSden : 0 < 4 * α * S ^ 2 := by positivity
  have hK : 0 < K := div_pos (Real.rpow_pos_of_pos hn0 _) hSden
  have hL : 0 < L := mul_pos (by norm_num) hK
  have hU : 0 < U := mul_pos (mul_pos (by norm_num) hs0) hK
  have hden (k : ℕ) : 0 < r k - q + 1 := by linarith [hrlo k]
  have hbase (k : ℕ) : A k = K * ((r k - q + 2) ^ 2 / (r k - q + 1)) := by
    dsimp only [A, stepBase, K]
    field_simp [hSden.ne', (hden k).ne']
  have hlo (k : ℕ) : K * (r k - q + 2) ≤ A k := by
    rw [hbase]
    apply mul_le_mul_of_nonneg_left _ hK.le
    apply (le_div_iff₀ (hden k)).2
    nlinarith only [ht k]
  have hlow (k : ℕ) : L ≤ A k := by
    rw [show L = K * 2 by dsimp only [L]; ring]
    exact (mul_le_mul_of_nonneg_left (show 2 ≤ r k - q + 2 by linarith [hrlo k, hq])
      hK.le).trans (hlo k)
  have hA (k : ℕ) : 0 < A k := hL.trans_le (hlow k)
  have hupp (k : ℕ) : A k ≤ U * a ^ k := by
    have hqbound : (r k - q + 2) ^ 2 / (r k - q + 1) ≤ 2 * (r k - q + 2) := by
      apply (div_le_iff₀ (hden k)).2
      nlinarith only [mul_nonneg (ht k).le
        (show 0 ≤ r k - q by linarith [hrlo k, hq])]
    calc
      A k ≤ K * (2 * (r k - q + 2)) := by
        rw [hbase]
        exact mul_le_mul_of_nonneg_left hqbound hK.le
      _ ≤ K * (2 * (s * a ^ k)) :=
        mul_le_mul_of_nonneg_left (by linarith [hrup k, hq2]) hK.le
      _ = U * a ^ k := by dsimp only [U]; ring
  have hAmono : Monotone A := by
    intro i j hij
    rw [hbase, hbase]
    apply mul_le_mul_of_nonneg_left _ hK.le
    have h := step_quotient_mono
      (x := r i - q + 1) (y := r j - q + 1)
      (by linarith [hrlo i, hq]) (by linarith [hmono.monotone hij])
    have hi : r i - q + 1 + 1 = r i - q + 2 := by ring
    have hj : r j - q + 1 + 1 = r j - q + 2 := by ring
    simpa only [hi, hj] using h
  let B := |Real.log L| + |Real.log U|
  let D := Real.log a
  let G (j : ℕ) := a⁻¹ ^ j * (B + (j : ℝ) * D)
  let T := B / (1 - a⁻¹) + D * (a⁻¹ / (1 - a⁻¹) ^ 2)
  have hB : 0 ≤ B := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hD : 0 ≤ D := Real.log_nonneg ha.le
  have hG (j : ℕ) : 0 ≤ G j := by dsimp [G]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hlog (j : ℕ) : |Real.log (A j)| ≤ B + (j : ℝ) * D := by
    have lower := (Real.log_le_log_iff hL (hA j)).2 (hlow j)
    have upper := (Real.log_le_log_iff (hA j) (mul_pos hU (hpow j))).2 (hupp j)
    rw [Real.log_mul hU.ne' (hpow j).ne', Real.log_pow] at upper
    apply abs_le.mpr
    constructor
    · dsimp only [B]
      linarith [neg_abs_le (Real.log L), abs_nonneg (Real.log U),
        mul_nonneg (Nat.cast_nonneg j) hD]
    · dsimp only [B, D]
      linarith [le_abs_self (Real.log U), abs_nonneg (Real.log L)]
  have hWG (j : ℕ) : ‖W j‖ ≤ G j := by
    dsimp only [W, G]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hinv0.le j)]
    exact mul_le_mul_of_nonneg_left (hlog j) (pow_nonneg hinv0.le j)
  have hGsum : HasSum G T := majorant_hasSum hinv0.le hinv1 B D
  have hWsum : Summable W := hGsum.summable.of_norm_bounded hWG
  have hCprod (k : ℕ) : C k = ∏ j ∈ range k, A j ^ (a ^ k * a⁻¹ ^ j / r k) := by
    dsimp only [C, coefficient]
    simp_rw [fun j : ℕ => Real.rpow_def_of_pos (hA j), ← Real.exp_sum]
    congr 1
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    field_simp [(hr k).ne', (hpow k).ne']
  have hCB (k : ℕ) : C k ≤ Cn := by
    have hsum : (∑ j ∈ range k, W j) ≤ T :=
      (sum_le_sum (fun j _ => (le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs] using hWG j))).trans
        (hGsum.summable.sum_le_tsum _ (fun j _ => hG j) |>.trans_eq hGsum.tsum_eq)
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ T / (r k / a ^ k) := div_le_div_of_nonneg_right hsum (div_nonneg (hr k).le (hpow k).le)
      _ ≤ T / d := div_le_div_of_nonneg_left hT hd (hscaleLo k)
  have hCrough (k : ℕ) : C (k + 1) ≤ largestBaseCoefficient a r A k := by
    rw [largestBaseCoefficient, sum_powers_reverse a ha0.ne', Real.rpow_def_of_pos (hA k)]
    apply Real.exp_le_exp.mpr
    have hsum : (∑ j ∈ range (k + 1), W j) ≤
        ∑ j ∈ range (k + 1), a⁻¹ ^ j * Real.log (A k) := by
      apply sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hinv0.le _)
      exact (Real.log_le_log_iff (hA j) (hA k)).2
        (hAmono (Nat.lt_succ_iff.mp (mem_range.mp hj)))
    refine (div_le_div_of_nonneg_right hsum (div_nonneg (hr _).le (hpow _).le)).trans ?_
    apply le_of_eq
    rw [← Finset.sum_mul, div_div_eq_mul_div]
    ring
  have hAtop : Tendsto A atTop atTop := by
    apply tendsto_atTop_mono hlo
    apply Tendsto.const_mul_atTop hK
    convert tendsto_atTop_add_const_right atTop (2 - q) hrTop using 1
    funext k
    ring
  have hrough : Tendsto (largestBaseCoefficient a r A) atTop atTop := by
    have hevent : ∀ᶠ k in atTop, 1 ≤ A k := hAtop.eventually_ge_atTop 1
    refine tendsto_atTop_mono' _ (hevent.mono fun k hk => ?_)
      ((tendsto_rpow_atTop (one_div_pos.mpr hs0)).comp hAtop)
    apply Real.rpow_le_rpow_of_exponent_le hk
    have hsum : a ^ (k + 1) ≤ ∑ j ∈ range (k + 1), a ^ (j + 1) := by
      rw [sum_range_succ]
      exact le_add_of_nonneg_left (sum_nonneg fun j _ => (hpow (j + 1)).le)
    have hscaled := mul_le_mul_of_nonneg_left hsum hs0.le
    exact (div_le_div_iff₀ hs0 (hr _)).2 (by nlinarith only [hrup (k + 1), hscaled])
  have hCtop : Tendsto C atTop (𝓝 (Real.exp ((∑' j : ℕ, W j) / d))) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      (hWsum.hasSum.tendsto_sum_nat.div hscaleTop hd.ne')
  refine ⟨hWsum, hCtop, hCprod, hCB, hCrough, hrough, ?_⟩
  intro Ω m hΩ hbΩ hm u μ normAt hLp hstep
  have hnormTop : Tendsto (fun k : ℕ => normAt s ^ (a ^ k * s / r k))
      atTop (𝓝 (normAt s ^ (s / d))) :=
    (Real.continuousAt_const_rpow' (div_pos hs0 hd).ne').tendsto.comp hratioTop
  refine ⟨hCtop.mul hnormTop, ?_, ?_⟩
  · intro hpositive
    exact hrough.atTop_mul_pos (Real.rpow_pos_of_pos hpositive _)
      (hnormTop.comp (tendsto_add_atTop_nat 1))
  intro k
  have hmem (j : ℕ) : MemLp u (ENNReal.ofReal (r j)) μ := by
    induction j with
    | zero => exact hLp
    | succ j ih => exact (hstep j ih).1
  have hnorm (t : ℝ) : 0 ≤ normAt t := lpNorm_nonneg
  have hexact := iterate_one_step ha0 hr hA ht hrec hzero (x := fun j => normAt (r j))
    (fun j => hnorm _) (fun j => (hstep j (hmem j)).2) k
  change normAt (r k) ≤ C k * normAt s ^ (a ^ k * s / r k) at hexact
  have huniform : normAt (r k) ≤ Cn * normAt s ^ (a ^ k * s / r k) :=
    hexact.trans (mul_le_mul_of_nonneg_right (hCB k) (Real.rpow_nonneg (hnorm s) _))
  refine ⟨hmem k, hexact, huniform, fun M hM => huniform.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (Real.rpow_le_rpow (hnorm s) (hM.trans (le_max_right 1 M))
    (div_nonneg (mul_nonneg (hpow k).le hs0.le) (hr k).le)).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le (le_max_left 1 M) (hratioLe k)
