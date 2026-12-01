import OMAStatements.S_mo_456433
import Mathlib

namespace OMA.P_mo_456433

open Real Filter Topology BigOperators Finset Set MeasureTheory

/-! ### Section 1: Gamma log-convexity, Wendel bounds, Stirling limit, and harmonic log-derivative -/

/-- Upper Wendel bound from log-convexity of `Γ`: for `x > 0` and `s ∈ [0, 1]`,
`Γ(x + s) ≤ Γ(x) * x ^ s`. -/
private lemma Gamma_add_le_mul_rpow {x s : ℝ} (hx : 0 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.Gamma (x + s) ≤ Real.Gamma x * x ^ s := by
  have h1 : x + s = (1 - s) * x + s * (x + 1) := by ring
  have hx1 : (0 : ℝ) < x + 1 := by linarith
  have hconv := Real.convexOn_log_Gamma.2 hx hx1 (by linarith : 0 ≤ 1 - s) hs0 (by ring)
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  rw [← h1] at hconv
  have hG1 : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx.ne'
  have hGx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hGxs : 0 < Real.Gamma (x + s) := Real.Gamma_pos_of_pos (by linarith)
  have hlog : Real.log (Real.Gamma (x + s)) ≤ Real.log (Real.Gamma x * x ^ s) := by
    rw [Real.log_mul hGx.ne' (Real.rpow_pos_of_pos hx s).ne', Real.log_rpow hx]
    rw [hG1, Real.log_mul hx.ne' hGx.ne'] at hconv
    linarith
  exact (Real.log_le_log_iff hGxs (mul_pos hGx (Real.rpow_pos_of_pos hx s))).mp hlog

/-- Lower Wendel bound: for `x > 0` and `s ∈ [0, 1]`,
`Γ(x) * x / (x + s) ^ (1 - s) ≤ Γ(x + s)`. -/
private lemma mul_div_rpow_le_Gamma_add {x s : ℝ} (hx : 0 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.Gamma x * x / (x + s) ^ (1 - s) ≤ Real.Gamma (x + s) := by
  have hxs : 0 < x + s := by linarith
  have hup := Gamma_add_le_mul_rpow hxs (by linarith : 0 ≤ 1 - s) (by linarith : 1 - s ≤ 1)
  have heq : (x + s) + (1 - s) = x + 1 := by ring
  rw [heq, Real.Gamma_add_one hx.ne'] at hup
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hxs (1 - s))]
  linarith

/-- For `s ∈ [0, 1]`, `Γ(t + s) / (Γ(t) * t ^ s) → 1` as `t → +∞`. -/
private lemma tendsto_Gamma_add_div_rpow_Icc {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Tendsto (fun t : ℝ => Real.Gamma (t + s) / (Real.Gamma t * t ^ s)) atTop (nhds 1) := by
  have hlo : Tendsto (fun t : ℝ => (t / (t + s)) ^ (1 - s)) atTop (nhds 1) := by
    have h1 : Tendsto (fun t : ℝ => t / (t + s)) atTop (nhds 1) := by
      have hinv : Tendsto (fun t : ℝ => (1 + s / t)⁻¹) atTop (nhds ((1 + 0)⁻¹)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds.div_atTop tendsto_id)).inv₀ (by norm_num)
      simp only [add_zero, inv_one] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop (max 0 (-s))] with t ht
      have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
      have hts : 0 < t + s := by have := lt_of_le_of_lt (le_max_right _ _) ht; linarith
      field_simp [ht0.ne', hts.ne']
    simpa only [Real.one_rpow] using h1.rpow_const (Or.inl (by norm_num : (1 : ℝ) ≠ 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hGt : 0 < Real.Gamma t := Real.Gamma_pos_of_pos ht
    have hts : 0 < t + s := by linarith
    have hlow := mul_div_rpow_le_Gamma_add ht hs0 hs1
    rw [le_div_iff₀ (mul_pos hGt (Real.rpow_pos_of_pos ht s))]
    have hrw : (t / (t + s)) ^ (1 - s) * (Real.Gamma t * t ^ s) =
        Real.Gamma t * t / (t + s) ^ (1 - s) := by
      rw [Real.div_rpow ht.le hts.le]
      have hpow : t ^ (1 - s) * t ^ s = t := by
        rw [← Real.rpow_add ht]; simp
      calc t ^ (1 - s) / (t + s) ^ (1 - s) * (Real.Gamma t * t ^ s)
          = Real.Gamma t * (t ^ (1 - s) * t ^ s) / (t + s) ^ (1 - s) := by ring
        _ = Real.Gamma t * t / (t + s) ^ (1 - s) := by rw [hpow]
    rw [hrw]
    exact hlow
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hGt : 0 < Real.Gamma t := Real.Gamma_pos_of_pos ht
    rw [div_le_one (mul_pos hGt (Real.rpow_pos_of_pos ht s))]
    exact Gamma_add_le_mul_rpow ht hs0 hs1

/-- Shift step for `Γ(t + c) / (Γ(t) * t ^ c) → 1`: if true for `c`, then true for `c + 1`. -/
private lemma tendsto_Gamma_add_div_rpow_succ {c : ℝ}
    (hc : Tendsto (fun t : ℝ => Real.Gamma (t + c) / (Real.Gamma t * t ^ c)) atTop (nhds 1)) :
    Tendsto (fun t : ℝ => Real.Gamma (t + (c + 1)) / (Real.Gamma t * t ^ (c + 1))) atTop (nhds 1) := by
  have h1 : Tendsto (fun t : ℝ => (t + c) / t) atTop (nhds 1) := by
    have h : Tendsto (fun t : ℝ => (1 : ℝ) + c / t) atTop (nhds (1 + 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop tendsto_id)
    simp only [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp [ht.ne']
  have hmul := hc.mul h1
  simp only [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-c))] with t ht
  have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have htc : 0 < t + c := by have := lt_of_le_of_lt (le_max_right _ _) ht; linarith
  have hG : Real.Gamma (t + (c + 1)) = (t + c) * Real.Gamma (t + c) := by
    rw [show t + (c + 1) = (t + c) + 1 by ring, Real.Gamma_add_one htc.ne']
  rw [hG, Real.rpow_add ht0, Real.rpow_one]
  field_simp [ht0.ne', (Real.Gamma_pos_of_pos ht0).ne', (Real.rpow_pos_of_pos ht0 c).ne']

/-- Shift downward: if true for `c + 1`, then true for `c`. -/
private lemma tendsto_Gamma_add_div_rpow_pred {c : ℝ}
    (hc : Tendsto (fun t : ℝ => Real.Gamma (t + (c + 1)) / (Real.Gamma t * t ^ (c + 1))) atTop (nhds 1)) :
    Tendsto (fun t : ℝ => Real.Gamma (t + c) / (Real.Gamma t * t ^ c)) atTop (nhds 1) := by
  have h1 : Tendsto (fun t : ℝ => t / (t + c)) atTop (nhds 1) := by
    have hinv : Tendsto (fun t : ℝ => (1 + c / t)⁻¹) atTop (nhds ((1 + 0)⁻¹)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop tendsto_id)).inv₀ (by norm_num)
    simp only [add_zero, inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (-c))] with t ht
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
    have htc : 0 < t + c := by have := lt_of_le_of_lt (le_max_right _ _) ht; linarith
    field_simp [ht0.ne', htc.ne']
  have hmul := hc.mul h1
  simp only [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-c))] with t ht
  have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have htc : 0 < t + c := by have := lt_of_le_of_lt (le_max_right _ _) ht; linarith
  have hG : Real.Gamma (t + (c + 1)) = (t + c) * Real.Gamma (t + c) := by
    rw [show t + (c + 1) = (t + c) + 1 by ring, Real.Gamma_add_one htc.ne']
  rw [hG, Real.rpow_add ht0, Real.rpow_one]
  field_simp [ht0.ne', htc.ne', (Real.Gamma_pos_of_pos ht0).ne', (Real.rpow_pos_of_pos ht0 c).ne']

/-- For any real `c`, `Γ(t + c) / (Γ(t) * t ^ c) → 1` as `t → +∞`. -/
private lemma tendsto_Gamma_add_div_rpow (c : ℝ) :
    Tendsto (fun t : ℝ => Real.Gamma (t + c) / (Real.Gamma t * t ^ c)) atTop (nhds 1) := by
  have hbase : ∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ (n : ℕ),
      Tendsto (fun t : ℝ => Real.Gamma (t + (s + n)) / (Real.Gamma t * t ^ (s + n))) atTop (nhds 1) := by
    intro s hs0 hs1 n
    induction n with
    | zero => simpa using tendsto_Gamma_add_div_rpow_Icc hs0 hs1
    | succ n ih =>
      have heq : s + ((n + 1 : ℕ) : ℝ) = (s + n) + 1 := by push_cast; ring
      rw [heq]
      exact tendsto_Gamma_add_div_rpow_succ ih
  have hneg : ∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ (n : ℕ),
      Tendsto (fun t : ℝ => Real.Gamma (t + (s - n)) / (Real.Gamma t * t ^ (s - n))) atTop (nhds 1) := by
    intro s hs0 hs1 n
    induction n with
    | zero => simpa using tendsto_Gamma_add_div_rpow_Icc hs0 hs1
    | succ n ih =>
      have heq : (s - ((n + 1 : ℕ) : ℝ)) + 1 = s - n := by push_cast; ring
      exact tendsto_Gamma_add_div_rpow_pred (by rwa [heq])
  let k : ℤ := ⌊c⌋
  let s : ℝ := c - (k : ℝ)
  have hs0 : 0 ≤ s := sub_nonneg.mpr (Int.floor_le c)
  have hs1 : s ≤ 1 := by linarith [Int.lt_floor_add_one c]
  rcases k with n | n
  · have hc : c = s + (n : ℕ) := by dsimp only [s]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; ring
    rw [hc]; exact hbase s hs0 hs1 n
  · have hc : c = s - ((n + 1 : ℕ) : ℝ) := by
      dsimp only [s]; rw [Int.negSucc_eq]; push_cast; ring
    rw [hc]; exact hneg s hs0 hs1 (n + 1)

/-- Stirling limit for the central trinomial ratio: `(3N)! / (N!^3 * 27^N) * N → √3 / (2π)`. -/
private lemma tendsto_trinomial_mul_nat :
    Tendsto (fun N : ℕ => ((3 * N).factorial : ℝ) / ((N.factorial : ℝ) ^ 3 * (27 : ℝ) ^ N) * (N : ℝ))
      atTop (nhds (Real.sqrt 3 / (2 * Real.pi))) := by
  have h1 := Stirling.tendsto_stirlingSeq_sqrt_pi
  have h3 : Tendsto (fun N : ℕ => Stirling.stirlingSeq (3 * N)) atTop (nhds (Real.sqrt Real.pi)) :=
    h1.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
  have hq : Tendsto (fun N : ℕ =>
      Stirling.stirlingSeq (3 * N) / (Stirling.stirlingSeq N) ^ 3 * (Real.sqrt 3 / 2))
      atTop (nhds (Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 3 * (Real.sqrt 3 / 2))) :=
    (h3.div (h1.pow 3) (by positivity)).mul tendsto_const_nhds
  have hlim : Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 3 * (Real.sqrt 3 / 2) =
      Real.sqrt 3 / (2 * Real.pi) := by
    have hsq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    calc Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 3 * (Real.sqrt 3 / 2)
        = 1 / (Real.sqrt Real.pi) ^ 2 * (Real.sqrt 3 / 2) := by field_simp [hne]
      _ = Real.sqrt 3 / (2 * Real.pi) := by rw [hsq]; ring
  rw [hlim] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h3N : ((3 * N : ℕ) : ℝ) = 3 * (N : ℝ) := by push_cast; ring
  change (((3 * N).factorial : ℝ) / (Real.sqrt (2 * ((3 * N : ℕ) : ℝ)) * (((3 * N : ℕ) : ℝ) / Real.exp 1) ^ (3 * N))) /
      ((N.factorial : ℝ) / (Real.sqrt (2 * (N : ℝ)) * ((N : ℝ) / Real.exp 1) ^ N)) ^ 3 * (Real.sqrt 3 / 2) =
    ((3 * N).factorial : ℝ) / ((N.factorial : ℝ) ^ 3 * (27 : ℝ) ^ N) * (N : ℝ)
  rw [h3N]
  have hpow3 : (3 * (N : ℝ) / Real.exp 1) ^ (3 * N) = (27 : ℝ) ^ N * ((N : ℝ) / Real.exp 1) ^ (3 * N) := by
    rw [show 3 * (N : ℝ) / Real.exp 1 = 3 * ((N : ℝ) / Real.exp 1) by ring, mul_pow, pow_mul]
    norm_num
  have hpow_cube : (((N : ℝ) / Real.exp 1) ^ N) ^ 3 = ((N : ℝ) / Real.exp 1) ^ (3 * N) := by
    rw [← pow_mul, mul_comm]
  have hrt : Real.sqrt (2 * (3 * (N : ℝ))) = Real.sqrt 3 * Real.sqrt (2 * (N : ℝ)) := by
    rw [show 2 * (3 * (N : ℝ)) = 3 * (2 * (N : ℝ)) by ring, Real.sqrt_mul (by norm_num)]
  have hrt3 : (Real.sqrt (2 * (N : ℝ))) ^ 3 = (2 * (N : ℝ)) * Real.sqrt (2 * (N : ℝ)) := by
    rw [pow_succ, Real.sq_sqrt (by positivity)]
  rw [div_pow (N.factorial : ℝ), mul_pow (Real.sqrt (2 * (N : ℝ))), hpow3, hpow_cube, hrt, hrt3]
  set f3 : ℝ := ((3 * N).factorial : ℝ)
  set f1 : ℝ := (N.factorial : ℝ)
  set s2 : ℝ := Real.sqrt (2 * (N : ℝ))
  set s3 : ℝ := Real.sqrt 3
  set p : ℝ := ((N : ℝ) / Real.exp 1) ^ (3 * N)
  set q : ℝ := (27 : ℝ) ^ N
  have hs2 : s2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs3 : s3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hp : p ≠ 0 := by positivity
  have hq0 : q ≠ 0 := by positivity
  have hf1 : f1 ≠ 0 := by positivity
  field_simp [hs2, hs3, hp, hq0, hf1, hNpos.ne']

/-- General Stirling-Gamma limit for any real `a`:
`Γ(1 + 3(a + N)) / (Γ(1 + a + N)^3 * 27^(a + N)) * (a + N) → √3 / (2π)` as `N → ∞`. -/
private lemma tendsto_Gamma_trinomial_shift (a : ℝ) :
    Tendsto (fun N : ℕ =>
      Real.Gamma (1 + 3 * (a + N)) / (Real.Gamma (1 + (a + N)) ^ 3 * (27 : ℝ) ^ (a + N)) * (a + N))
      atTop (nhds (Real.sqrt 3 / (2 * Real.pi))) := by
  have hN_atTop : Tendsto (fun N : ℕ => ((N : ℝ) + 1)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h3N_atTop : Tendsto (fun N : ℕ => (3 * (N : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3)).atTop_add tendsto_const_nhds
  have hnum : Tendsto (fun N : ℕ =>
      Real.Gamma ((3 * (N : ℝ) + 1) + 3 * a) / (Real.Gamma (3 * (N : ℝ) + 1) * (3 * (N : ℝ) + 1) ^ (3 * a)))
      atTop (nhds 1) :=
    (tendsto_Gamma_add_div_rpow (3 * a)).comp h3N_atTop
  have hden : Tendsto (fun N : ℕ =>
      Real.Gamma (((N : ℝ) + 1) + a) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ a))
      atTop (nhds 1) :=
    (tendsto_Gamma_add_div_rpow a).comp hN_atTop
  have hpow_ratio : Tendsto (fun N : ℕ =>
      ((3 * (N : ℝ) + 1) / (3 * ((N : ℝ) + 1))) ^ (3 * a)) atTop (nhds 1) := by
    have hbase : Tendsto (fun N : ℕ => (3 * (N : ℝ) + 1) / (3 * ((N : ℝ) + 1))) atTop (nhds 1) := by
      have h : Tendsto (fun N : ℕ => (3 + 1 / (N : ℝ)) / (3 + 3 / (N : ℝ))) atTop (nhds ((3 + 0) / (3 + 0))) :=
        ((tendsto_const_nhds (x := (3 : ℝ))).add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).div
          ((tendsto_const_nhds (x := (3 : ℝ))).add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)) (by norm_num)
      simp only [add_zero, div_self (by norm_num : (3 : ℝ) ≠ 0)] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      field_simp [hNpos.ne']
    simpa only [Real.one_rpow] using hbase.rpow_const (Or.inl (by norm_num : (1 : ℝ) ≠ 0))
  have hlin : Tendsto (fun N : ℕ => (a + (N : ℝ)) / (N : ℝ)) atTop (nhds 1) := by
    have h : Tendsto (fun N : ℕ => a / (N : ℝ) + 1) atTop (nhds (0 + 1)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add (tendsto_const_nhds (x := (1 : ℝ)))
    simp only [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    field_simp [hNpos.ne']
  have hprod : Tendsto (fun N : ℕ =>
      (Real.Gamma ((3 * (N : ℝ) + 1) + 3 * a) / (Real.Gamma (3 * (N : ℝ) + 1) * (3 * (N : ℝ) + 1) ^ (3 * a))) /
      (Real.Gamma (((N : ℝ) + 1) + a) / (Real.Gamma ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ a)) ^ 3 *
      ((3 * (N : ℝ) + 1) / (3 * ((N : ℝ) + 1))) ^ (3 * a) *
      ((a + (N : ℝ)) / (N : ℝ)) *
      (((3 * N).factorial : ℝ) / ((N.factorial : ℝ) ^ 3 * (27 : ℝ) ^ N) * (N : ℝ)))
      atTop (nhds (Real.sqrt 3 / (2 * Real.pi))) := by
    have h := (((hnum.div (hden.pow 3) (by norm_num)).mul hpow_ratio).mul hlin).mul tendsto_trinomial_mul_nat
    simpa only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, one_pow, div_one, one_mul] using h
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (-a) + 1))] with N hN
  have hN1_ge : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNa_pos : (0 : ℝ) < ((N : ℝ) + 1) + a := by
    have h2 : Nat.ceil (-a) + 1 ≤ N := le_trans (le_max_right _ _) hN
    have h3 : -a ≤ (Nat.ceil (-a) : ℝ) := Nat.le_ceil (-a)
    have h4 : ((Nat.ceil (-a) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
    push_cast at h4; linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have h3N1 : (0 : ℝ) < 3 * (N : ℝ) + 1 := by linarith
  have hG3N : Real.Gamma (3 * (N : ℝ) + 1) = ((3 * N).factorial : ℝ) := by
    rw [show 3 * (N : ℝ) + 1 = ((3 * N : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  have hGN : Real.Gamma ((N : ℝ) + 1) = (N.factorial : ℝ) := Real.Gamma_nat_eq_factorial N
  have hrpow27 : (27 : ℝ) ^ (a + (N : ℝ)) = (27 : ℝ) ^ a * (27 : ℝ) ^ N := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 27), Real.rpow_natCast]
  have h27a : (27 : ℝ) ^ a = (3 : ℝ) ^ (3 * a) := by
    rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have h3a_split : (3 * ((N : ℝ) + 1)) ^ (3 * a) = (27 : ℝ) ^ a * (((N : ℝ) + 1) ^ a) ^ 3 := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hN1.le, ← h27a,
      show (((N : ℝ) + 1) ^ a) ^ 3 = ((N : ℝ) + 1) ^ (3 * a) by
        rw [← Real.rpow_natCast (((N : ℝ) + 1) ^ a) 3, ← Real.rpow_mul hN1.le]; ring_nf]
  rw [Real.div_rpow h3N1.le (by positivity : (0 : ℝ) ≤ 3 * ((N : ℝ) + 1)), h3a_split, hrpow27]
  rw [show 1 + 3 * (a + (N : ℝ)) = (3 * (N : ℝ) + 1) + 3 * a by ring,
      show 1 + (a + (N : ℝ)) = ((N : ℝ) + 1) + a by ring]
  rw [hG3N, hGN]
  set f3 : ℝ := ((3 * N).factorial : ℝ)
  set f1 : ℝ := (N.factorial : ℝ)
  set p3 : ℝ := (3 * (N : ℝ) + 1) ^ (3 * a)
  set p1 : ℝ := ((N : ℝ) + 1) ^ a
  set q1 : ℝ := (27 : ℝ) ^ a
  set q2 : ℝ := (27 : ℝ) ^ N
  set g3 : ℝ := Real.Gamma (3 * (N : ℝ) + 1 + 3 * a)
  set g1 : ℝ := Real.Gamma ((N : ℝ) + 1 + a)
  have hf3 : f3 ≠ 0 := by positivity
  have hf1 : f1 ≠ 0 := by positivity
  have hp3 : p3 ≠ 0 := (Real.rpow_pos_of_pos h3N1 _).ne'
  have hp1 : p1 ≠ 0 := (Real.rpow_pos_of_pos hN1 _).ne'
  have hq1 : q1 ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hq2 : q2 ≠ 0 := by positivity
  have hg1 : g1 ≠ 0 := (Real.Gamma_pos_of_pos hNa_pos).ne'
  field_simp [hf3, hf1, hp3, hp1, hq1, hq2, hg1, hNpos.ne']

/-! ### Gamma logarithmic derivative and harmonic numbers -/

private noncomputable def gammaLogDeriv (x : ℝ) : ℝ := deriv Real.Gamma x / Real.Gamma x

private lemma hasDerivAt_Gamma_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.Gamma (deriv Real.Gamma x) x :=
  (Real.differentiableAt_Gamma (fun m => by linarith [Nat.cast_nonneg (α := ℝ) m])).hasDerivAt

private lemma gammaLogDeriv_add_one {x : ℝ} (hx : 0 < x) :
    gammaLogDeriv (x + 1) = gammaLogDeriv x + 1 / x := by
  have hG1 : HasDerivAt (fun t => Real.Gamma (t + 1)) (deriv Real.Gamma (x + 1)) x := by
    have h := (hasDerivAt_Gamma_pos (by linarith : 0 < x + 1)).comp x ((hasDerivAt_id x).add_const 1)
    simpa only [Function.comp_def, id_eq, mul_one] using h
  have hG2 : HasDerivAt (fun t => t * Real.Gamma t) (1 * Real.Gamma x + x * deriv Real.Gamma x) x :=
    (hasDerivAt_id x).mul (hasDerivAt_Gamma_pos hx)
  have heq : (fun t => t * Real.Gamma t) =ᶠ[nhds x] (fun t => Real.Gamma (t + 1)) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact (Real.Gamma_add_one ht.ne').symm
  have hder : deriv Real.Gamma (x + 1) = Real.Gamma x + x * deriv Real.Gamma x := by
    have := (hG1.congr_of_eventuallyEq heq).unique hG2
    linarith
  unfold gammaLogDeriv
  rw [hder, Real.Gamma_add_one hx.ne']
  have hGx : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  field_simp [hx.ne', hGx]
  ring

private lemma gammaLogDeriv_nat_add_one (m : ℕ) :
    gammaLogDeriv ((m : ℝ) + 1) = gammaLogDeriv 1 + (harmonic m : ℝ) := by
  induction m with
  | zero => simp [harmonic]
  | succ m ih =>
    rw [harmonic_succ]
    push_cast
    rw [gammaLogDeriv_add_one (by positivity : (0 : ℝ) < (m : ℝ) + 1), ih]
    ring

/-- Convexity bound on `gammaLogDeriv`: for `x > 1`, `log (x - 1) ≤ gammaLogDeriv x ≤ log x`. -/
private lemma log_sub_one_le_gammaLogDeriv_le_log {x : ℝ} (hx : 1 < x) :
    Real.log (x - 1) ≤ gammaLogDeriv x ∧ gammaLogDeriv x ≤ Real.log x := by
  have hGx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos (by linarith)
  have hder : HasDerivAt (Real.log ∘ Real.Gamma) (gammaLogDeriv x) x := by
    unfold gammaLogDeriv
    exact (hasDerivAt_Gamma_pos (by linarith)).log hGx.ne'
  have hconv := Real.convexOn_log_Gamma
  have hslope_tendsto : Tendsto (slope (Real.log ∘ Real.Gamma) x) (nhdsWithin x {x}ᶜ) (nhds (gammaLogDeriv x)) :=
    hasDerivAt_iff_tendsto_slope.mp hder
  constructor
  · have hmono : ∀ᶠ y in nhdsWithin x (Set.Iio x),
        Real.log (Real.Gamma x) - Real.log (Real.Gamma (x - 1)) ≤ slope (Real.log ∘ Real.Gamma) x y := by
      filter_upwards [Ioo_mem_nhdsLT (by linarith : x - 1 < x)] with y hy
      have hsec := hconv.2 (Set.mem_Ioi.mpr (by linarith : 0 < x - 1))
        (Set.mem_Ioi.mpr (by linarith : 0 < x)) (by linarith [hy.2] : 0 ≤ x - y)
        (by linarith [hy.1] : 0 ≤ 1 - (x - y)) (by ring)
      simp only [Function.comp_apply, smul_eq_mul] at hsec
      rw [show (x - y) * (x - 1) + (1 - (x - y)) * x = y by ring] at hsec
      rw [slope_def_field]
      simp only [Function.comp_apply]
      have hyx : 0 < x - y := by linarith [hy.2]
      rw [show (Real.log (Real.Gamma y) - Real.log (Real.Gamma x)) / (y - x) =
          (Real.log (Real.Gamma x) - Real.log (Real.Gamma y)) / (x - y) by
        rw [← neg_div_neg_eq]; ring_nf]
      rw [le_div_iff₀ hyx]
      linarith
    have ht : Tendsto (slope (Real.log ∘ Real.Gamma) x) (nhdsWithin x (Set.Iio x)) (nhds (gammaLogDeriv x)) :=
      hslope_tendsto.mono_left (nhdsWithin_mono x fun y hy => ne_of_lt hy)
    have hle : Real.log (Real.Gamma x) - Real.log (Real.Gamma (x - 1)) ≤ gammaLogDeriv x :=
      ge_of_tendsto ht hmono
    have hG : Real.Gamma x = (x - 1) * Real.Gamma (x - 1) := by
      conv_lhs => rw [show x = (x - 1) + 1 by ring]
      exact Real.Gamma_add_one (by linarith)
    rw [hG, Real.log_mul (by linarith) (Real.Gamma_pos_of_pos (by linarith)).ne'] at hle
    linarith
  · have hmono : ∀ᶠ y in nhdsWithin x (Set.Ioi x),
        slope (Real.log ∘ Real.Gamma) x y ≤ Real.log (Real.Gamma (x + 1)) - Real.log (Real.Gamma x) := by
      filter_upwards [Ioo_mem_nhdsGT (by linarith : x < x + 1)] with y hy
      have hsec := hconv.2 (Set.mem_Ioi.mpr (by linarith : 0 < x))
        (Set.mem_Ioi.mpr (by linarith : 0 < x + 1)) (by linarith [hy.2] : 0 ≤ 1 - (y - x))
        (by linarith [hy.1] : 0 ≤ y - x) (by ring)
      simp only [Function.comp_apply, smul_eq_mul] at hsec
      rw [show (1 - (y - x)) * x + (y - x) * (x + 1) = y by ring] at hsec
      rw [slope_def_field]
      simp only [Function.comp_apply]
      have hyx : 0 < y - x := by linarith [hy.1]
      rw [div_le_iff₀ hyx]
      linarith
    have ht : Tendsto (slope (Real.log ∘ Real.Gamma) x) (nhdsWithin x (Set.Ioi x)) (nhds (gammaLogDeriv x)) :=
      hslope_tendsto.mono_left (nhdsWithin_mono x fun y hy => ne_of_gt hy)
    have hle : gammaLogDeriv x ≤ Real.log (Real.Gamma (x + 1)) - Real.log (Real.Gamma x) :=
      le_of_tendsto ht hmono
    rw [Real.Gamma_add_one (by linarith : x ≠ 0), Real.log_mul (by linarith : x ≠ 0) hGx.ne'] at hle
    linarith

/-! ### Section 2: The 2-variable WZ pair `(F, G)` and master identity -/

private noncomputable def U (a x : ℝ) : ℝ :=
  Real.Gamma (1 + 3 * a) * Real.Gamma (4 * x + 1 + 2 * a) * Real.Gamma (3 * x + 1) /
  (Real.Gamma (1 + a) * Real.Gamma (x + 1) * Real.Gamma (x + 1 + a) *
   Real.Gamma (x + 1 + 2 * a) * Real.Gamma (2 * x + 1 + a) * Real.Gamma (2 * x + 2) *
   (27 : ℝ) ^ a * (729 : ℝ) ^ x)

private noncomputable def F (a x : ℝ) : ℝ :=
  (66 * x ^ 2 + (37 + 60 * a) * x + (4 + 26 * a)) * U a x

private noncomputable def G (a x : ℝ) : ℝ :=
  27 * x * (2 * x + 1) * (3 * x + 1) / (x + 2 * a + 1) * U a x

private lemma U_pos {a x : ℝ} (ha : -(1 / 8 : ℝ) ≤ a) (hx : -(1 / 8 : ℝ) ≤ x) :
    0 < U a x := by
  unfold U
  have h1 : 0 < Real.Gamma (1 + 3 * a) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (4 * x + 1 + 2 * a) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.Gamma (3 * x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < Real.Gamma (1 + a) := Real.Gamma_pos_of_pos (by linarith)
  have h5 : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h6 : 0 < Real.Gamma (x + 1 + a) := Real.Gamma_pos_of_pos (by linarith)
  have h7 : 0 < Real.Gamma (x + 1 + 2 * a) := Real.Gamma_pos_of_pos (by linarith)
  have h8 : 0 < Real.Gamma (2 * x + 1 + a) := Real.Gamma_pos_of_pos (by linarith)
  have h9 : 0 < Real.Gamma (2 * x + 2) := Real.Gamma_pos_of_pos (by linarith)
  have h10 : (0 : ℝ) < (27 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) a
  have h11 : (0 : ℝ) < (729 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
  positivity

private lemma U_zero_nat (k : ℕ) : U 0 (k : ℝ) = OMA.S_mo_456433.c k := by
  unfold U OMA.S_mo_456433.c
  simp only [mul_zero, add_zero, Real.Gamma_one, Real.rpow_zero, Real.rpow_natCast, one_mul, mul_one]
  have h4k : Real.Gamma (4 * (k : ℝ) + 1) = ((4 * k).factorial : ℝ) := by
    rw [show 4 * (k : ℝ) + 1 = ((4 * k : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  have h3k : Real.Gamma (3 * (k : ℝ) + 1) = ((3 * k).factorial : ℝ) := by
    rw [show 3 * (k : ℝ) + 1 = ((3 * k : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  have h2k : Real.Gamma (2 * (k : ℝ) + 1) = ((2 * k).factorial : ℝ) := by
    rw [show 2 * (k : ℝ) + 1 = ((2 * k : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  have h2k1 : Real.Gamma (2 * (k : ℝ) + 2) = ((2 * k + 1).factorial : ℝ) := by
    rw [show 2 * (k : ℝ) + 2 = ((2 * k + 1 : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  have hk : Real.Gamma ((k : ℝ) + 1) = (k.factorial : ℝ) := Real.Gamma_nat_eq_factorial k
  rw [h4k, h3k, h2k, h2k1, hk]
  have hch1 : ((2 * k).choose k : ℝ) * (k.factorial : ℝ) * (k.factorial : ℝ) = ((2 * k).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
    rw [show 2 * k - k = k by omega] at h
    exact_mod_cast h
  have hch2 : ((3 * k).choose k : ℝ) * (k.factorial : ℝ) * ((2 * k).factorial : ℝ) = ((3 * k).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 3 * k)
    rw [show 3 * k - k = 2 * k by omega] at h
    exact_mod_cast h
  have hch3 : ((4 * k).choose (2 * k) : ℝ) * ((2 * k).factorial : ℝ) * ((2 * k).factorial : ℝ) =
      ((4 * k).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * k ≤ 4 * k)
    rw [show 4 * k - 2 * k = 2 * k by omega] at h
    exact_mod_cast h
  have hfac2k1 : ((2 * k + 1).factorial : ℝ) = (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac2k1, Nat.cast_mul, Nat.cast_mul]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  rw [← hch3, ← hch2]
  calc (((4 * k).choose (2 * k) : ℝ) * ((2 * k).factorial : ℝ) * ((2 * k).factorial : ℝ)) *
        (((3 * k).choose k : ℝ) * (k.factorial : ℝ) * ((2 * k).factorial : ℝ)) *
        ((2 * (k : ℝ) + 1) * 729 ^ k)
      = ((2 * k).factorial : ℝ) * ((3 * k).choose k : ℝ) * ((4 * k).choose (2 * k) : ℝ) *
        ((k.factorial : ℝ) * ((2 * k).factorial : ℝ) * ((2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ)) * 729 ^ k) := by
        ring
    _ = (((2 * k).choose k : ℝ) * (k.factorial : ℝ) * (k.factorial : ℝ)) *
        ((3 * k).choose k : ℝ) * ((4 * k).choose (2 * k) : ℝ) *
        ((k.factorial : ℝ) * ((2 * k).factorial : ℝ) * ((2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ)) * 729 ^ k) := by
        rw [hch1]
    _ = _ := by ring

private lemma U_shift_a {a x : ℝ} (ha : -(1 / 8 : ℝ) ≤ a) (hx : -(1 / 8 : ℝ) ≤ x) :
    U (a + 1) x =
      ((3 * a + 1) * (3 * a + 2) * (3 * a + 3) * (4 * x + 2 * a + 1) * (4 * x + 2 * a + 2)) /
      (27 * (a + 1) * (x + a + 1) * (x + 2 * a + 1) * (x + 2 * a + 2) * (2 * x + a + 1)) * U a x := by
  unfold U
  have hG3a : Real.Gamma (1 + 3 * (a + 1)) =
      (3 * a + 3) * (3 * a + 2) * (3 * a + 1) * Real.Gamma (1 + 3 * a) := by
    rw [show 1 + 3 * (a + 1) = (3 * a + 3) + 1 by ring, Real.Gamma_add_one (by linarith),
        show 3 * a + 3 = (3 * a + 2) + 1 by ring, Real.Gamma_add_one (by linarith),
        show 3 * a + 2 = (3 * a + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
        show 3 * a + 1 = 1 + 3 * a by ring]
    ring
  have hG4x : Real.Gamma (4 * x + 1 + 2 * (a + 1)) =
      (4 * x + 2 * a + 2) * (4 * x + 2 * a + 1) * Real.Gamma (4 * x + 1 + 2 * a) := by
    rw [show 4 * x + 1 + 2 * (a + 1) = (4 * x + 2 * a + 2) + 1 by ring, Real.Gamma_add_one (by linarith),
        show 4 * x + 2 * a + 2 = (4 * x + 2 * a + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
        show 4 * x + 2 * a + 1 = 4 * x + 1 + 2 * a by ring]
    ring
  have hG1a : Real.Gamma (1 + (a + 1)) = (a + 1) * Real.Gamma (1 + a) := by
    rw [show 1 + (a + 1) = (1 + a) + 1 by ring, Real.Gamma_add_one (by linarith)]; ring
  have hGxa : Real.Gamma (x + 1 + (a + 1)) = (x + a + 1) * Real.Gamma (x + 1 + a) := by
    rw [show x + 1 + (a + 1) = (x + 1 + a) + 1 by ring, Real.Gamma_add_one (by linarith)]; ring
  have hGx2a : Real.Gamma (x + 1 + 2 * (a + 1)) =
      (x + 2 * a + 2) * (x + 2 * a + 1) * Real.Gamma (x + 1 + 2 * a) := by
    rw [show x + 1 + 2 * (a + 1) = (x + 2 * a + 2) + 1 by ring, Real.Gamma_add_one (by linarith),
        show x + 2 * a + 2 = (x + 2 * a + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
        show x + 2 * a + 1 = x + 1 + 2 * a by ring]
    ring
  have hG2xa : Real.Gamma (2 * x + 1 + (a + 1)) = (2 * x + a + 1) * Real.Gamma (2 * x + 1 + a) := by
    rw [show 2 * x + 1 + (a + 1) = (2 * x + 1 + a) + 1 by ring, Real.Gamma_add_one (by linarith)]; ring
  have h27 : (27 : ℝ) ^ (a + 1) = 27 * (27 : ℝ) ^ a := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 27), Real.rpow_one]; ring
  rw [hG3a, hG4x, hG1a, hGxa, hGx2a, hG2xa, h27]
  set N := Real.Gamma (1 + 3 * a) * Real.Gamma (4 * x + 1 + 2 * a) * Real.Gamma (3 * x + 1)
  set D := Real.Gamma (1 + a) * Real.Gamma (x + 1) * Real.Gamma (x + 1 + a) *
    Real.Gamma (x + 1 + 2 * a) * Real.Gamma (2 * x + 1 + a) * Real.Gamma (2 * x + 2) *
    (27 : ℝ) ^ a * (729 : ℝ) ^ x
  have hDpos : 0 < D := by
    have h1 := Real.Gamma_pos_of_pos (by linarith : 0 < 1 + a)
    have h2 := Real.Gamma_pos_of_pos (by linarith : 0 < x + 1)
    have h3 := Real.Gamma_pos_of_pos (by linarith : 0 < x + 1 + a)
    have h4 := Real.Gamma_pos_of_pos (by linarith : 0 < x + 1 + 2 * a)
    have h5 := Real.Gamma_pos_of_pos (by linarith : 0 < 2 * x + 1 + a)
    have h6 := Real.Gamma_pos_of_pos (by linarith : 0 < 2 * x + 2)
    have h7 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 27) a
    have h8 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 729) x
    positivity
  set cN := (3 * a + 1) * (3 * a + 2) * (3 * a + 3) * (4 * x + 2 * a + 1) * (4 * x + 2 * a + 2)
  set cD := 27 * (a + 1) * (x + a + 1) * (x + 2 * a + 1) * (x + 2 * a + 2) * (2 * x + a + 1)
  have hcD : cD ≠ 0 := by
    have : 0 < cD := by
      have : 0 < a + 1 := by linarith
      have : 0 < x + a + 1 := by linarith
      have : 0 < x + 2 * a + 1 := by linarith
      have : 0 < x + 2 * a + 2 := by linarith
      have : 0 < 2 * x + a + 1 := by linarith
      positivity
    exact this.ne'
  have hnum_eq : (3 * a + 3) * (3 * a + 2) * (3 * a + 1) * Real.Gamma (1 + 3 * a) *
      ((4 * x + 2 * a + 2) * (4 * x + 2 * a + 1) * Real.Gamma (4 * x + 1 + 2 * a)) *
      Real.Gamma (3 * x + 1) = cN * N := by dsimp only [cN, N]; ring
  have hden_eq : (a + 1) * Real.Gamma (1 + a) * Real.Gamma (x + 1) *
      ((x + a + 1) * Real.Gamma (x + 1 + a)) *
      ((x + 2 * a + 2) * (x + 2 * a + 1) * Real.Gamma (x + 1 + 2 * a)) *
      ((2 * x + a + 1) * Real.Gamma (2 * x + 1 + a)) * Real.Gamma (2 * x + 2) *
      (27 * (27 : ℝ) ^ a) * (729 : ℝ) ^ x = cD * D := by dsimp only [cD, D]; ring
  rw [hnum_eq, hden_eq, div_mul_div_comm]

private lemma U_shift_x {a x : ℝ} (ha : -(1 / 8 : ℝ) ≤ a) (hx : -(1 / 8 : ℝ) ≤ x) :
    U a (x + 1) =
      ((4 * x + 2 * a + 1) * (4 * x + 2 * a + 2) * (4 * x + 2 * a + 3) * (4 * x + 2 * a + 4) *
       (3 * x + 1) * (3 * x + 2) * (3 * x + 3)) /
      (729 * (x + 1) * (x + a + 1) * (x + 2 * a + 1) * (2 * x + a + 1) * (2 * x + a + 2) *
       (2 * x + 2) * (2 * x + 3)) * U a x := by
  unfold U
  have hG4x : Real.Gamma (4 * (x + 1) + 1 + 2 * a) =
      (4 * x + 2 * a + 4) * (4 * x + 2 * a + 3) * (4 * x + 2 * a + 2) * (4 * x + 2 * a + 1) *
        Real.Gamma (4 * x + 1 + 2 * a) := by
    rw [show 4 * (x + 1) + 1 + 2 * a = (4 * x + 2 * a + 4) + 1 by ring, Real.Gamma_add_one (by linarith),
        show 4 * x + 2 * a + 4 = (4 * x + 2 * a + 3) + 1 by ring, Real.Gamma_add_one (by linarith),
        show 4 * x + 2 * a + 3 = (4 * x + 2 * a + 2) + 1 by ring, Real.Gamma_add_one (by linarith),
        show 4 * x + 2 * a + 2 = (4 * x + 2 * a + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
        show 4 * x + 2 * a + 1 = 4 * x + 1 + 2 * a by ring]
    ring
  have hG3x : Real.Gamma (3 * (x + 1) + 1) =
      (3 * x + 3) * (3 * x + 2) * (3 * x + 1) * Real.Gamma (3 * x + 1) := by
    rw [show 3 * (x + 1) + 1 = (3 * x + 3) + 1 by ring, Real.Gamma_add_one (by linarith),
        show 3 * x + 3 = (3 * x + 2) + 1 by ring, Real.Gamma_add_one (by linarith),
        show 3 * x + 2 = (3 * x + 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
    ring
  have hGx1 : Real.Gamma ((x + 1) + 1) = (x + 1) * Real.Gamma (x + 1) :=
    Real.Gamma_add_one (by linarith)
  have hGxa : Real.Gamma ((x + 1) + 1 + a) = (x + a + 1) * Real.Gamma (x + 1 + a) := by
    rw [show (x + 1) + 1 + a = (x + 1 + a) + 1 by ring, Real.Gamma_add_one (by linarith)]; ring
  have hGx2a : Real.Gamma ((x + 1) + 1 + 2 * a) = (x + 2 * a + 1) * Real.Gamma (x + 1 + 2 * a) := by
    rw [show (x + 1) + 1 + 2 * a = (x + 1 + 2 * a) + 1 by ring, Real.Gamma_add_one (by linarith)]; ring
  have hG2xa : Real.Gamma (2 * (x + 1) + 1 + a) =
      (2 * x + a + 2) * (2 * x + a + 1) * Real.Gamma (2 * x + 1 + a) := by
    rw [show 2 * (x + 1) + 1 + a = (2 * x + a + 2) + 1 by ring, Real.Gamma_add_one (by linarith),
        show 2 * x + a + 2 = (2 * x + a + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
        show 2 * x + a + 1 = 2 * x + 1 + a by ring]
    ring
  have hG2x2 : Real.Gamma (2 * (x + 1) + 2) =
      (2 * x + 3) * (2 * x + 2) * Real.Gamma (2 * x + 2) := by
    rw [show 2 * (x + 1) + 2 = (2 * x + 3) + 1 by ring, Real.Gamma_add_one (by linarith),
        show 2 * x + 3 = (2 * x + 2) + 1 by ring, Real.Gamma_add_one (by linarith)]
    ring
  have h729 : (729 : ℝ) ^ (x + 1) = 729 * (729 : ℝ) ^ x := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 729), Real.rpow_one]; ring
  rw [hG4x, hG3x, hGx1, hGxa, hGx2a, hG2xa, hG2x2, h729]
  set N := Real.Gamma (1 + 3 * a) * Real.Gamma (4 * x + 1 + 2 * a) * Real.Gamma (3 * x + 1)
  set D := Real.Gamma (1 + a) * Real.Gamma (x + 1) * Real.Gamma (x + 1 + a) *
    Real.Gamma (x + 1 + 2 * a) * Real.Gamma (2 * x + 1 + a) * Real.Gamma (2 * x + 2) *
    (27 : ℝ) ^ a * (729 : ℝ) ^ x
  set cN := (4 * x + 2 * a + 1) * (4 * x + 2 * a + 2) * (4 * x + 2 * a + 3) * (4 * x + 2 * a + 4) *
    (3 * x + 1) * (3 * x + 2) * (3 * x + 3)
  set cD := 729 * (x + 1) * (x + a + 1) * (x + 2 * a + 1) * (2 * x + a + 1) * (2 * x + a + 2) *
    (2 * x + 2) * (2 * x + 3)
  have hnum_eq : Real.Gamma (1 + 3 * a) *
      ((4 * x + 2 * a + 4) * (4 * x + 2 * a + 3) * (4 * x + 2 * a + 2) * (4 * x + 2 * a + 1) *
        Real.Gamma (4 * x + 1 + 2 * a)) *
      ((3 * x + 3) * (3 * x + 2) * (3 * x + 1) * Real.Gamma (3 * x + 1)) = cN * N := by
    dsimp only [cN, N]; ring
  have hden_eq : Real.Gamma (1 + a) * ((x + 1) * Real.Gamma (x + 1)) *
      ((x + a + 1) * Real.Gamma (x + 1 + a)) *
      ((x + 2 * a + 1) * Real.Gamma (x + 1 + 2 * a)) *
      ((2 * x + a + 2) * (2 * x + a + 1) * Real.Gamma (2 * x + 1 + a)) *
      ((2 * x + 3) * (2 * x + 2) * Real.Gamma (2 * x + 2)) *
      (27 : ℝ) ^ a * (729 * (729 : ℝ) ^ x) = cD * D := by
    dsimp only [cD, D]; ring
  rw [hnum_eq, hden_eq, div_mul_div_comm]

/-- The exact 2-variable WZ identity: `F(a + 1, x) - F(a, x) = G(a, x + 1) - G(a, x)`. -/
private lemma wz_identity {a x : ℝ} (ha : -(1 / 8 : ℝ) ≤ a) (hx : -(1 / 8 : ℝ) ≤ x) :
    F (a + 1) x - F a x = G a (x + 1) - G a x := by
  unfold F G
  rw [U_shift_a ha hx, U_shift_x ha hx]
  have hrat : (66 * x ^ 2 + (37 + 60 * (a + 1)) * x + (4 + 26 * (a + 1))) *
      (((3 * a + 1) * (3 * a + 2) * (3 * a + 3) * (4 * x + 2 * a + 1) * (4 * x + 2 * a + 2)) /
       (27 * (a + 1) * (x + a + 1) * (x + 2 * a + 1) * (x + 2 * a + 2) * (2 * x + a + 1))) -
      (66 * x ^ 2 + (37 + 60 * a) * x + (4 + 26 * a)) =
      27 * (x + 1) * (2 * (x + 1) + 1) * (3 * (x + 1) + 1) / ((x + 1) + 2 * a + 1) *
      (((4 * x + 2 * a + 1) * (4 * x + 2 * a + 2) * (4 * x + 2 * a + 3) * (4 * x + 2 * a + 4) *
        (3 * x + 1) * (3 * x + 2) * (3 * x + 3)) /
       (729 * (x + 1) * (x + a + 1) * (x + 2 * a + 1) * (2 * x + a + 1) * (2 * x + a + 2) *
        (2 * x + 2) * (2 * x + 3))) -
      27 * x * (2 * x + 1) * (3 * x + 1) / (x + 2 * a + 1) := by
    rw [show (x + 1) + 2 * a + 1 = x + 2 * a + 2 by ring,
        show 2 * (x + 1) + 1 = 2 * x + 3 by ring,
        show 3 * (x + 1) + 1 = 3 * x + 4 by ring]
    have h1 : 0 < a + 1 := by linarith
    have h2 : 0 < x + 1 := by linarith
    have h3 : 0 < x + a + 1 := by linarith
    have h4 : 0 < x + 2 * a + 1 := by linarith
    have h5 : 0 < x + 2 * a + 2 := by linarith
    have h6 : 0 < 2 * x + a + 1 := by linarith
    have h7 : 0 < 2 * x + a + 2 := by linarith
    have h8 : 0 < 2 * x + 2 := by linarith
    have h9 : 0 < 2 * x + 3 := by linarith
    set D1 := 27 * (a + 1) * (x + a + 1) * (x + 2 * a + 1) * (x + 2 * a + 2) * (2 * x + a + 1)
    set D2 := 729 * (x + 1) * (x + a + 1) * (x + 2 * a + 1) * (2 * x + a + 1) * (2 * x + a + 2) *
      (2 * x + 2) * (2 * x + 3)
    have hD1 : D1 ≠ 0 := by positivity
    have hD2 : D2 ≠ 0 := by positivity
    have hD : (x + 2 * a + 2) * D1 * D2 ≠ 0 := by positivity
    apply mul_right_cancel₀ hD
    simp only [sub_mul]
    have ht1 : (66 * x ^ 2 + (37 + 60 * (a + 1)) * x + (4 + 26 * (a + 1))) *
        (((3 * a + 1) * (3 * a + 2) * (3 * a + 3) * (4 * x + 2 * a + 1) * (4 * x + 2 * a + 2)) / D1) *
        ((x + 2 * a + 2) * D1 * D2) =
        (66 * x ^ 2 + (37 + 60 * (a + 1)) * x + (4 + 26 * (a + 1))) *
        ((3 * a + 1) * (3 * a + 2) * (3 * a + 3) * (4 * x + 2 * a + 1) * (4 * x + 2 * a + 2)) *
        ((x + 2 * a + 2) * D2) := by
      rw [show (66 * x ^ 2 + (37 + 60 * (a + 1)) * x + (4 + 26 * (a + 1))) *
          (((3 * a + 1) * (3 * a + 2) * (3 * a + 3) * (4 * x + 2 * a + 1) * (4 * x + 2 * a + 2)) / D1) *
          ((x + 2 * a + 2) * D1 * D2) =
          (66 * x ^ 2 + (37 + 60 * (a + 1)) * x + (4 + 26 * (a + 1))) *
          (((3 * a + 1) * (3 * a + 2) * (3 * a + 3) * (4 * x + 2 * a + 1) * (4 * x + 2 * a + 2)) / D1 * D1) *
          ((x + 2 * a + 2) * D2) by ring, div_mul_cancel₀ _ hD1]
    have ht3 : 27 * (x + 1) * (2 * x + 3) * (3 * x + 4) / (x + 2 * a + 2) *
        (((4 * x + 2 * a + 1) * (4 * x + 2 * a + 2) * (4 * x + 2 * a + 3) * (4 * x + 2 * a + 4) *
          (3 * x + 1) * (3 * x + 2) * (3 * x + 3)) / D2) *
        ((x + 2 * a + 2) * D1 * D2) =
        27 * (x + 1) * (2 * x + 3) * (3 * x + 4) *
        ((4 * x + 2 * a + 1) * (4 * x + 2 * a + 2) * (4 * x + 2 * a + 3) * (4 * x + 2 * a + 4) *
          (3 * x + 1) * (3 * x + 2) * (3 * x + 3)) * D1 := by
      rw [show 27 * (x + 1) * (2 * x + 3) * (3 * x + 4) / (x + 2 * a + 2) *
          (((4 * x + 2 * a + 1) * (4 * x + 2 * a + 2) * (4 * x + 2 * a + 3) * (4 * x + 2 * a + 4) *
            (3 * x + 1) * (3 * x + 2) * (3 * x + 3)) / D2) *
          ((x + 2 * a + 2) * D1 * D2) =
          (27 * (x + 1) * (2 * x + 3) * (3 * x + 4) / (x + 2 * a + 2) * (x + 2 * a + 2)) *
          (((4 * x + 2 * a + 1) * (4 * x + 2 * a + 2) * (4 * x + 2 * a + 3) * (4 * x + 2 * a + 4) *
            (3 * x + 1) * (3 * x + 2) * (3 * x + 3)) / D2 * D2) * D1 by ring,
          div_mul_cancel₀ _ h5.ne', div_mul_cancel₀ _ hD2]
    have ht4 : 27 * x * (2 * x + 1) * (3 * x + 1) / (x + 2 * a + 1) * ((x + 2 * a + 2) * D1 * D2) =
        27 * x * (2 * x + 1) * (3 * x + 1) *
        (27 * (a + 1) * (x + a + 1) * (x + 2 * a + 2) * (2 * x + a + 1)) * ((x + 2 * a + 2) * D2) := by
      have hD1_fac : D1 = (x + 2 * a + 1) * (27 * (a + 1) * (x + a + 1) * (x + 2 * a + 2) * (2 * x + a + 1)) := by
        dsimp only [D1]; ring
      rw [hD1_fac]
      rw [show 27 * x * (2 * x + 1) * (3 * x + 1) / (x + 2 * a + 1) *
          ((x + 2 * a + 2) * ((x + 2 * a + 1) * (27 * (a + 1) * (x + a + 1) * (x + 2 * a + 2) * (2 * x + a + 1))) * D2) =
          (27 * x * (2 * x + 1) * (3 * x + 1) / (x + 2 * a + 1) * (x + 2 * a + 1)) *
          (27 * (a + 1) * (x + a + 1) * (x + 2 * a + 2) * (2 * x + a + 1)) * ((x + 2 * a + 2) * D2) by ring,
          div_mul_cancel₀ _ h4.ne']
    rw [ht1, ht3, ht4]
    dsimp only [D1, D2]
    ring
  calc _ = ((66 * x ^ 2 + (37 + 60 * (a + 1)) * x + (4 + 26 * (a + 1))) *
        (((3 * a + 1) * (3 * a + 2) * (3 * a + 3) * (4 * x + 2 * a + 1) * (4 * x + 2 * a + 2)) /
         (27 * (a + 1) * (x + a + 1) * (x + 2 * a + 1) * (x + 2 * a + 2) * (2 * x + a + 1))) -
        (66 * x ^ 2 + (37 + 60 * a) * x + (4 + 26 * a))) * U a x := by ring
    _ = _ := by rw [hrat]; ring

/-- Uniform geometric ratio bound: for `a ≥ -1/10` and `x ≥ 7/8`, `U a (x + 1) ≤ (2 / 3) * U a x`. -/
private lemma U_shift_x_le_two_thirds {a x : ℝ} (ha : -(1 / 10 : ℝ) ≤ a) (hx : (7 / 8 : ℝ) ≤ x) :
    U a (x + 1) ≤ (2 / 3 : ℝ) * U a x := by
  rw [U_shift_x (by linarith) (by linarith)]
  have hU : 0 < U a x := U_pos (by linarith) (by linarith)
  refine mul_le_mul_of_nonneg_right ?_ hU.le
  have hd1 : (0 : ℝ) < x + 1 := by linarith
  have hd2 : (0 : ℝ) < x + a + 1 := by linarith
  have hd3 : (0 : ℝ) < x + 2 * a + 1 := by linarith
  have hd4 : (0 : ℝ) < 2 * x + a + 1 := by linarith
  have hd5 : (0 : ℝ) < 2 * x + a + 2 := by linarith
  have hd6 : (0 : ℝ) < 2 * x + 2 := by linarith
  have hd7 : (0 : ℝ) < 2 * x + 3 := by linarith
  have h1 : (4 * x + 2 * a + 1) / (2 * x + a + 1) ≤ 2 := by rw [div_le_iff₀ hd4]; linarith
  have h2 : (4 * x + 2 * a + 2) / (2 * x + a + 2) ≤ 2 := by rw [div_le_iff₀ hd5]; linarith
  have h3 : (4 * x + 2 * a + 3) / (x + a + 1) ≤ 4 := by rw [div_le_iff₀ hd2]; linarith
  have h4 : (4 * x + 2 * a + 4) / (x + 2 * a + 1) ≤ 9 / 2 := by rw [div_le_iff₀ hd3]; linarith
  have h5 : (3 * x + 1) / (2 * x + 2) ≤ 3 / 2 := by rw [div_le_iff₀ hd6]; linarith
  have h6 : (3 * x + 2) / (2 * x + 3) ≤ 3 / 2 := by rw [div_le_iff₀ hd7]; linarith
  have h7 : (3 * x + 3) / (x + 1) = 3 := by field_simp [hd1.ne']
  have hn1 : 0 ≤ (4 * x + 2 * a + 1) / (2 * x + a + 1) := div_nonneg (by linarith) hd4.le
  have hn2 : 0 ≤ (4 * x + 2 * a + 2) / (2 * x + a + 2) := div_nonneg (by linarith) hd5.le
  have hn3 : 0 ≤ (4 * x + 2 * a + 3) / (x + a + 1) := div_nonneg (by linarith) hd2.le
  have hn4 : 0 ≤ (4 * x + 2 * a + 4) / (x + 2 * a + 1) := div_nonneg (by linarith) hd3.le
  have hn5 : 0 ≤ (3 * x + 1) / (2 * x + 2) := div_nonneg (by linarith) hd6.le
  have hn6 : 0 ≤ (3 * x + 2) / (2 * x + 3) := div_nonneg (by linarith) hd7.le
  have hprod : ((4 * x + 2 * a + 1) / (2 * x + a + 1)) *
      ((4 * x + 2 * a + 2) / (2 * x + a + 2)) *
      ((4 * x + 2 * a + 3) / (x + a + 1)) *
      ((4 * x + 2 * a + 4) / (x + 2 * a + 1)) *
      ((3 * x + 1) / (2 * x + 2)) *
      ((3 * x + 2) / (2 * x + 3)) *
      ((3 * x + 3) / (x + 1)) / 729 ≤ 2 / 3 := by
    have hm1 := mul_le_mul h1 h2 hn2 (by norm_num)
    have hm2 := mul_le_mul hm1 h3 hn3 (by norm_num)
    have hm3 := mul_le_mul hm2 h4 hn4 (by norm_num)
    have hm4 := mul_le_mul hm3 h5 hn5 (by norm_num)
    have hm5 := mul_le_mul hm4 h6 hn6 (by norm_num)
    rw [h7]
    linarith
  refine le_trans (le_of_eq ?_) hprod
  field_simp [hd1.ne', hd2.ne', hd3.ne', hd4.ne', hd5.ne', hd6.ne', hd7.ne']

/-- Uniform geometric bound: for `a ≥ -1/10`, `b ≥ -1/8`, and `k : ℕ`,
`U a (k + b) ≤ max (U a b) ((3 / 2) * U a (1 + b)) * (2 / 3) ^ k`. -/
private lemma U_add_nat_le {a b : ℝ} (ha : -(1 / 10 : ℝ) ≤ a) (hb : -(1 / 8 : ℝ) ≤ b) (k : ℕ) :
    U a ((k : ℝ) + b) ≤ max (U a b) ((3 / 2 : ℝ) * U a (1 + b)) * (2 / 3 : ℝ) ^ k := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one]
    exact le_max_left _ _
  | succ k ih =>
    rcases k with _ | k
    · simp only [zero_add, Nat.cast_one, pow_one]
      have hle : (3 / 2 : ℝ) * U a (1 + b) ≤ max (U a b) ((3 / 2 : ℝ) * U a (1 + b)) := le_max_right _ _
      have := mul_le_mul_of_nonneg_right hle (by norm_num : (0 : ℝ) ≤ 2 / 3)
      linarith
    · have hstep : U a (((k + 1 + 1 : ℕ) : ℝ) + b) ≤ (2 / 3 : ℝ) * U a (((k + 1 : ℕ) : ℝ) + b) := by
        rw [show ((k + 1 + 1 : ℕ) : ℝ) + b = (((k + 1 : ℕ) : ℝ) + b) + 1 by push_cast; ring]
        exact U_shift_x_le_two_thirds ha (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
      refine hstep.trans ?_
      rw [pow_succ']
      have := mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 2 / 3)
      linarith

/-- Helper: `((k + 1 : ℕ) : ℝ) ^ d * r ^ k` is summable for `0 ≤ r < 1`. -/
private lemma summable_poly_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ) :
    Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ d * r ^ k) := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    have hk0 : k ≠ 0 := by simpa using hk
    rw [zero_pow hk0, mul_zero]
  · refine summable_of_ratio_test_tendsto_lt_one hr1 ?_ ?_
    · filter_upwards with k; positivity
    · have h1 : Tendsto (fun k : ℕ => (1 + 1 / ((k : ℝ) + 1)) ^ d * r) atTop (nhds ((1 + 0) ^ d * r)) :=
        (((tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).pow d).mul tendsto_const_nhds
      simp only [add_zero, one_pow, one_mul] at h1
      refine h1.congr' ?_
      filter_upwards with k
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      rw [pow_succ]
      push_cast
      have hdiv : ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) = 1 + 1 / ((k : ℝ) + 1) := by
        field_simp [hk1.ne']
      rw [← hdiv, div_pow]
      field_simp [hk1.ne', hrpos.ne']

private lemma summable_F {a b : ℝ} (ha : -(1 / 10 : ℝ) ≤ a) (hb : -(1 / 8 : ℝ) ≤ b) :
    Summable (fun k : ℕ => F a ((k : ℝ) + b)) := by
  set M := max (U a b) ((3 / 2 : ℝ) * U a (1 + b))
  have hM : 0 ≤ M := le_trans (U_pos (by linarith) hb).le (le_max_left _ _)
  set C := (66 * (|b| + 1) ^ 2 + (37 + 60 * |a|) * (|b| + 1) + (4 + 26 * |a|)) * M
  refine Summable.of_norm_bounded (g := fun k : ℕ => C * (((k + 1 : ℕ) : ℝ) ^ 2 * (2 / 3 : ℝ) ^ k))
    ((summable_poly_mul_geom (by norm_num) (by norm_num) 2).mul_left C) ?_
  intro k
  unfold F
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (U_pos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k]))]
  have hx : |(k : ℝ) + b| ≤ ((k + 1 : ℕ) : ℝ) * (|b| + 1) := by
    have h1 : |(k : ℝ) + b| ≤ (k : ℝ) + |b| := by
      calc |(k : ℝ) + b| ≤ |(k : ℝ)| + |b| := abs_add_le _ _
        _ = (k : ℝ) + |b| := by rw [abs_of_nonneg (Nat.cast_nonneg k)]
    push_cast; nlinarith [abs_nonneg b, Nat.cast_nonneg (α := ℝ) k]
  have hpoly : |66 * ((k : ℝ) + b) ^ 2 + (37 + 60 * a) * ((k : ℝ) + b) + (4 + 26 * a)| ≤
      (66 * (|b| + 1) ^ 2 + (37 + 60 * |a|) * (|b| + 1) + (4 + 26 * |a|)) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : |66 * ((k : ℝ) + b) ^ 2 + (37 + 60 * a) * ((k : ℝ) + b) + (4 + 26 * a)| ≤
        66 * |(k : ℝ) + b| ^ 2 + (37 + 60 * |a|) * |(k : ℝ) + b| + (4 + 26 * |a|) := by
      have ha1 : |37 + 60 * a| ≤ 37 + 60 * |a| := by
        calc |37 + 60 * a| ≤ |37| + |60 * a| := abs_add_le _ _
          _ = 37 + 60 * |a| := by rw [abs_of_nonneg (by norm_num), abs_mul, abs_of_nonneg (by norm_num)]
      have ha2 : |4 + 26 * a| ≤ 4 + 26 * |a| := by
        calc |4 + 26 * a| ≤ |4| + |26 * a| := abs_add_le _ _
          _ = 4 + 26 * |a| := by rw [abs_of_nonneg (by norm_num), abs_mul, abs_of_nonneg (by norm_num)]
      have htri := abs_add_le (66 * ((k : ℝ) + b) ^ 2 + (37 + 60 * a) * ((k : ℝ) + b)) (4 + 26 * a)
      have htri2 := abs_add_le (66 * ((k : ℝ) + b) ^ 2) ((37 + 60 * a) * ((k : ℝ) + b))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 66), abs_pow, abs_mul] at htri2
      nlinarith [abs_nonneg ((k : ℝ) + b)]
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    have hsq : |(k : ℝ) + b| ^ 2 ≤ ((|b| + 1) ^ 2) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg _) hx
      nlinarith
    have hlin : |(k : ℝ) + b| ≤ (|b| + 1) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have hkk : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      nlinarith [abs_nonneg b, hx, hkk]
    have hconst : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    nlinarith [abs_nonneg a, abs_nonneg b]
  have hU := U_add_nat_le ha hb k
  have hmul := mul_le_mul hpoly hU (U_pos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])).le
    (by positivity)
  linarith [show (66 * (|b| + 1) ^ 2 + (37 + 60 * |a|) * (|b| + 1) + (4 + 26 * |a|)) *
      ((k + 1 : ℕ) : ℝ) ^ 2 * (M * (2 / 3 : ℝ) ^ k) =
      C * (((k + 1 : ℕ) : ℝ) ^ 2 * (2 / 3 : ℝ) ^ k) by dsimp only [C]; ring]

private lemma tendsto_G_zero {a b : ℝ} (ha : -(1 / 10 : ℝ) ≤ a) (hb : -(1 / 8 : ℝ) ≤ b) :
    Tendsto (fun k : ℕ => G a ((k : ℝ) + b)) atTop (nhds 0) := by
  set M := max (U a b) ((3 / 2 : ℝ) * U a (1 + b))
  have hM : 0 ≤ M := le_trans (U_pos (by linarith) hb).le (le_max_left _ _)
  have hsum : Summable (fun k : ℕ => (27 * 12 * (|b| + 2) ^ 3 * M) * (((k + 1 : ℕ) : ℝ) ^ 3 * (2 / 3 : ℝ) ^ k)) :=
    (summable_poly_mul_geom (by norm_num) (by norm_num) 3).mul_left _
  refine (Summable.of_norm_bounded hsum ?_).tendsto_atTop_zero
  intro k
  unfold G
  have hden : (1 / 2 : ℝ) ≤ ((k : ℝ) + b) + 2 * a + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hU := U_add_nat_le ha hb k
  have hUpos := U_pos (a := a) (x := (k : ℝ) + b) (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hUpos, abs_of_pos (by linarith : 0 < ((k : ℝ) + b) + 2 * a + 1)]
  have hnum : |27 * ((k : ℝ) + b) * (2 * ((k : ℝ) + b) + 1) * (3 * ((k : ℝ) + b) + 1)| ≤
      27 * 6 * (|b| + 2) ^ 3 * ((k + 1 : ℕ) : ℝ) ^ 3 := by
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    have hk_abs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
    have hab : |(k : ℝ) + b| ≤ (k : ℝ) + |b| := by
      calc |(k : ℝ) + b| ≤ |(k : ℝ)| + |b| := abs_add_le (k : ℝ) b
        _ = (k : ℝ) + |b| := by rw [hk_abs]
    have h1 : |(k : ℝ) + b| ≤ (|b| + 2) * ((k + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith [abs_nonneg b, Nat.cast_nonneg (α := ℝ) k, hab]
    have h2 : |2 * ((k : ℝ) + b) + 1| ≤ 2 * (|b| + 2) * ((k + 1 : ℕ) : ℝ) := by
      have htri := abs_add_le (2 * ((k : ℝ) + b)) 1
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)] at htri
      push_cast; nlinarith [abs_nonneg b, Nat.cast_nonneg (α := ℝ) k, hab]
    have h3 : |3 * ((k : ℝ) + b) + 1| ≤ 3 * (|b| + 2) * ((k + 1 : ℕ) : ℝ) := by
      have htri := abs_add_le (3 * ((k : ℝ) + b)) 1
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)] at htri
      push_cast; nlinarith [abs_nonneg b, Nat.cast_nonneg (α := ℝ) k, hab]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 27)]
    have hm1 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have hm2 := mul_le_mul hm1 h3 (abs_nonneg _) (by positivity)
    nlinarith
  have hdiv : |27 * ((k : ℝ) + b) * (2 * ((k : ℝ) + b) + 1) * (3 * ((k : ℝ) + b) + 1)| /
      (((k : ℝ) + b) + 2 * a + 1) ≤ 27 * 12 * (|b| + 2) ^ 3 * ((k + 1 : ℕ) : ℝ) ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have hpos3 : 0 ≤ (|b| + 2) ^ 3 * ((k + 1 : ℕ) : ℝ) ^ 3 := by positivity
    nlinarith [hnum, hden, hpos3]
  have hmul := mul_le_mul hdiv hU hUpos.le (by positivity)
  linarith [show 27 * 12 * (|b| + 2) ^ 3 * ((k + 1 : ℕ) : ℝ) ^ 3 * (M * (2 / 3 : ℝ) ^ k) =
      (27 * 12 * (|b| + 2) ^ 3 * M) * (((k + 1 : ℕ) : ℝ) ^ 3 * (2 / 3 : ℝ) ^ k) by ring]

private lemma tsum_F_shift {a b : ℝ} (ha : -(1 / 10 : ℝ) ≤ a) (hb : -(1 / 8 : ℝ) ≤ b) :
    (∑' k : ℕ, F (a + 1) ((k : ℝ) + b)) - (∑' k : ℕ, F a ((k : ℝ) + b)) = -G a b := by
  have h1 := (summable_F (by linarith : -(1 / 10 : ℝ) ≤ a + 1) hb).hasSum
  have h2 := (summable_F ha hb).hasSum
  have hsub := (h1.sub h2).tendsto_sum_nat
  have hteles : ∀ M : ℕ, ∑ k ∈ Finset.range M, (F (a + 1) ((k : ℝ) + b) - F a ((k : ℝ) + b)) =
      G a ((M : ℝ) + b) - G a b := by
    intro M
    have hcongr : ∑ k ∈ Finset.range M, (F (a + 1) ((k : ℝ) + b) - F a ((k : ℝ) + b)) =
        ∑ k ∈ Finset.range M, (G a (((k + 1 : ℕ) : ℝ) + b) - G a ((k : ℝ) + b)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show ((k + 1 : ℕ) : ℝ) + b = ((k : ℝ) + b) + 1 by push_cast; ring]
      exact wz_identity (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [hcongr, Finset.sum_range_sub (fun k : ℕ => G a ((k : ℝ) + b)) M]
    simp
  simp_rw [hteles] at hsub
  have hlim : Tendsto (fun M : ℕ => G a ((M : ℝ) + b) - G a b) atTop (nhds (0 - G a b)) :=
    (tendsto_G_zero ha hb).sub tendsto_const_nhds
  rw [zero_sub] at hlim
  exact tendsto_nhds_unique hsub hlim

private lemma tsum_F_shift_nat {a b : ℝ} (ha : -(1 / 10 : ℝ) ≤ a) (hb : -(1 / 8 : ℝ) ≤ b) (N : ℕ) :
    (∑' k : ℕ, F a ((k : ℝ) + b)) =
      (∑' k : ℕ, F (a + (N : ℝ)) ((k : ℝ) + b)) + ∑ n ∈ Finset.range N, G (a + (n : ℝ)) b := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep := tsum_F_shift (a := a + (N : ℝ)) (b := b) (by linarith [Nat.cast_nonneg (α := ℝ) N]) hb
    rw [show a + ((N + 1 : ℕ) : ℝ) = (a + (N : ℝ)) + 1 by push_cast; ring]
    linarith

/-- Limit term in the `a → ∞` WZ limit. -/
private noncomputable def Hterm (x : ℝ) : ℝ :=
  (60 * x + 26) * (Real.Gamma (3 * x + 1) / (Real.Gamma (x + 1) * Real.Gamma (2 * x + 2))) *
    (8 / 729 : ℝ) ^ x

/-- Pointwise limit of `U (a + N) x * (a + N)` as `N → ∞`. -/
private lemma tendsto_U_shift_mul {a x : ℝ} (hx : -(1 / 8 : ℝ) ≤ x) :
    Tendsto (fun N : ℕ => U (a + (N : ℝ)) x * (a + (N : ℝ))) atTop
      (nhds (Real.sqrt 3 / (2 * Real.pi) *
        (Real.Gamma (3 * x + 1) / (Real.Gamma (x + 1) * Real.Gamma (2 * x + 2))) * (8 / 729 : ℝ) ^ x)) := by
  have htri := tendsto_Gamma_trinomial_shift a
  have haN_atTop : Tendsto (fun N : ℕ => a + (N : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop a tendsto_natCast_atTop_atTop
  have h1_atTop : Tendsto (fun N : ℕ => a + (N : ℝ) + 1) atTop atTop :=
    haN_atTop.atTop_add tendsto_const_nhds
  have h2_atTop : Tendsto (fun N : ℕ => 2 * (a + (N : ℝ)) + 1) atTop atTop :=
    (haN_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
  have hg4x : Tendsto (fun N : ℕ =>
      Real.Gamma ((2 * (a + (N : ℝ)) + 1) + 4 * x) /
      (Real.Gamma (2 * (a + (N : ℝ)) + 1) * (2 * (a + (N : ℝ)) + 1) ^ (4 * x))) atTop (nhds 1) :=
    (tendsto_Gamma_add_div_rpow (4 * x)).comp h2_atTop
  have hgx2 : Tendsto (fun N : ℕ =>
      Real.Gamma ((2 * (a + (N : ℝ)) + 1) + x) /
      (Real.Gamma (2 * (a + (N : ℝ)) + 1) * (2 * (a + (N : ℝ)) + 1) ^ x)) atTop (nhds 1) :=
    (tendsto_Gamma_add_div_rpow x).comp h2_atTop
  have hgx1 : Tendsto (fun N : ℕ =>
      Real.Gamma ((a + (N : ℝ) + 1) + x) /
      (Real.Gamma (a + (N : ℝ) + 1) * (a + (N : ℝ) + 1) ^ x)) atTop (nhds 1) :=
    (tendsto_Gamma_add_div_rpow x).comp h1_atTop
  have hg2x1 : Tendsto (fun N : ℕ =>
      Real.Gamma ((a + (N : ℝ) + 1) + 2 * x) /
      (Real.Gamma (a + (N : ℝ) + 1) * (a + (N : ℝ) + 1) ^ (2 * x))) atTop (nhds 1) :=
    (tendsto_Gamma_add_div_rpow (2 * x)).comp h1_atTop
  have h2ratio : Tendsto (fun N : ℕ =>
      ((2 * (a + (N : ℝ)) + 1) / (a + (N : ℝ) + 1)) ^ (3 * x)) atTop (nhds ((2 : ℝ) ^ (3 * x))) := by
    have hbase : Tendsto (fun N : ℕ => (2 * (a + (N : ℝ)) + 1) / (a + (N : ℝ) + 1)) atTop (nhds 2) := by
      have h : Tendsto (fun N : ℕ => (2 + (2 * a + 1) / (N : ℝ)) / (1 + (a + 1) / (N : ℝ))) atTop
          (nhds ((2 + 0) / (1 + 0))) :=
        ((tendsto_const_nhds (x := (2 : ℝ))).add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).div
          ((tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)) (by norm_num)
      simp only [add_zero, div_one] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (|a| + 2)))] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by
        have : 1 ≤ N := le_trans (le_max_left _ _) hN
        exact_mod_cast (by omega : 0 < N)
      have hden : 0 < a + (N : ℝ) + 1 := by
        have h2 : Nat.ceil (|a| + 2) ≤ N := le_trans (le_max_right _ _) hN
        have h3 : |a| + 2 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h2)
        linarith [neg_abs_le a]
      have hden2 : (N : ℝ) + (a + 1) ≠ 0 := by linarith
      field_simp [hNpos.ne', hden.ne', hden2]
      ring
    exact hbase.rpow_const (Or.inl (by norm_num : (2 : ℝ) ≠ 0))
  have h8x : (2 : ℝ) ^ (3 * x) / (729 : ℝ) ^ x = (8 / 729 : ℝ) ^ x := by
    rw [show (2 : ℝ) ^ (3 * x) = (8 : ℝ) ^ x by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]]
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 8) (by norm_num : (0 : ℝ) ≤ 729)]
  have hprod : Tendsto (fun N : ℕ =>
      (Real.Gamma (1 + 3 * (a + (N : ℝ))) / (Real.Gamma (1 + (a + (N : ℝ))) ^ 3 * (27 : ℝ) ^ (a + (N : ℝ))) * (a + (N : ℝ))) *
      (Real.Gamma ((2 * (a + (N : ℝ)) + 1) + 4 * x) /
        (Real.Gamma (2 * (a + (N : ℝ)) + 1) * (2 * (a + (N : ℝ)) + 1) ^ (4 * x))) /
      ((Real.Gamma ((2 * (a + (N : ℝ)) + 1) + x) /
        (Real.Gamma (2 * (a + (N : ℝ)) + 1) * (2 * (a + (N : ℝ)) + 1) ^ x)) *
       (Real.Gamma ((a + (N : ℝ) + 1) + x) /
        (Real.Gamma (a + (N : ℝ) + 1) * (a + (N : ℝ) + 1) ^ x)) *
       (Real.Gamma ((a + (N : ℝ) + 1) + 2 * x) /
        (Real.Gamma (a + (N : ℝ) + 1) * (a + (N : ℝ) + 1) ^ (2 * x)))) *
      ((2 * (a + (N : ℝ)) + 1) / (a + (N : ℝ) + 1)) ^ (3 * x) *
      (Real.Gamma (3 * x + 1) / (Real.Gamma (x + 1) * Real.Gamma (2 * x + 2) * (729 : ℝ) ^ x)))
      atTop (nhds (Real.sqrt 3 / (2 * Real.pi) *
        (Real.Gamma (3 * x + 1) / (Real.Gamma (x + 1) * Real.Gamma (2 * x + 2))) * (8 / 729 : ℝ) ^ x)) := by
    have h := (((htri.mul hg4x).div ((hgx2.mul hgx1).mul hg2x1) (by norm_num)).mul h2ratio).mul
      (tendsto_const_nhds (x := Real.Gamma (3 * x + 1) / (Real.Gamma (x + 1) * Real.Gamma (2 * x + 2) * (729 : ℝ) ^ x)))
    have hval : Real.sqrt 3 / (2 * Real.pi) * 1 / (1 * 1 * 1) * (2 : ℝ) ^ (3 * x) *
        (Real.Gamma (3 * x + 1) / (Real.Gamma (x + 1) * Real.Gamma (2 * x + 2) * (729 : ℝ) ^ x)) =
        Real.sqrt 3 / (2 * Real.pi) *
        (Real.Gamma (3 * x + 1) / (Real.Gamma (x + 1) * Real.Gamma (2 * x + 2))) * (8 / 729 : ℝ) ^ x := by
      rw [← h8x]; ring
    rw [hval] at h
    simpa only [Pi.mul_apply, Pi.div_apply] using h
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil (|a| + 2))] with N hN
  have haN : 1 < a + (N : ℝ) := by
    have h2 : |a| + 2 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
    linarith [neg_abs_le a]
  unfold U
  have ht1 : 0 < a + (N : ℝ) + 1 := by linarith
  have ht2 : 0 < 2 * (a + (N : ℝ)) + 1 := by linarith
  have hp2 : (2 * (a + (N : ℝ)) + 1) ^ (4 * x) / (2 * (a + (N : ℝ)) + 1) ^ x =
      (2 * (a + (N : ℝ)) + 1) ^ (3 * x) := by
    rw [← Real.rpow_sub ht2]; ring_nf
  have hp1 : (a + (N : ℝ) + 1) ^ x * (a + (N : ℝ) + 1) ^ (2 * x) =
      (a + (N : ℝ) + 1) ^ (3 * x) := by
    rw [← Real.rpow_add ht1]; ring_nf
  rw [Real.div_rpow ht2.le ht1.le]
  rw [show 4 * x + 1 + 2 * (a + (N : ℝ)) = (2 * (a + (N : ℝ)) + 1) + 4 * x by ring,
      show x + 1 + 2 * (a + (N : ℝ)) = (2 * (a + (N : ℝ)) + 1) + x by ring,
      show x + 1 + (a + (N : ℝ)) = (a + (N : ℝ) + 1) + x by ring,
      show 2 * x + 1 + (a + (N : ℝ)) = (a + (N : ℝ) + 1) + 2 * x by ring,
      show 1 + (a + (N : ℝ)) = a + (N : ℝ) + 1 by ring]
  set G1 := Real.Gamma (a + (N : ℝ) + 1)
  set G2 := Real.Gamma (2 * (a + (N : ℝ)) + 1)
  set G3a := Real.Gamma (1 + 3 * (a + (N : ℝ)))
  set G4x := Real.Gamma ((2 * (a + (N : ℝ)) + 1) + 4 * x)
  set Gx2 := Real.Gamma ((2 * (a + (N : ℝ)) + 1) + x)
  set Gx1 := Real.Gamma ((a + (N : ℝ) + 1) + x)
  set G2x1 := Real.Gamma ((a + (N : ℝ) + 1) + 2 * x)
  set G3x := Real.Gamma (3 * x + 1)
  set Gx := Real.Gamma (x + 1)
  set G2x2 := Real.Gamma (2 * x + 2)
  have hG1 : G1 ≠ 0 := (Real.Gamma_pos_of_pos ht1).ne'
  have hG2 : G2 ≠ 0 := (Real.Gamma_pos_of_pos ht2).ne'
  have hGx2 : Gx2 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGx1 : Gx1 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2x1 : G2x1 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGx : Gx ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2x2 : G2x2 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h27 : (27 : ℝ) ^ (a + (N : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have h729 : (729 : ℝ) ^ x ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hr1 : (a + (N : ℝ) + 1) ^ x ≠ 0 := (Real.rpow_pos_of_pos ht1 _).ne'
  have hr2 : (a + (N : ℝ) + 1) ^ (2 * x) ≠ 0 := (Real.rpow_pos_of_pos ht1 _).ne'
  have hr3 : (a + (N : ℝ) + 1) ^ (3 * x) ≠ 0 := (Real.rpow_pos_of_pos ht1 _).ne'
  have hs1 : (2 * (a + (N : ℝ)) + 1) ^ x ≠ 0 := (Real.rpow_pos_of_pos ht2 _).ne'
  have hs3 : (2 * (a + (N : ℝ)) + 1) ^ (3 * x) ≠ 0 := (Real.rpow_pos_of_pos ht2 _).ne'
  have hs4 : (2 * (a + (N : ℝ)) + 1) ^ (4 * x) ≠ 0 := (Real.rpow_pos_of_pos ht2 _).ne'
  rw [← hp1, ← hp2]
  field_simp [hG1, hG2, hGx2, hGx1, hG2x1, hGx, hG2x2, h27, h729, hr1, hr2, hs1, hs4]

private lemma tendsto_F_shift {a x : ℝ} (hx : -(1 / 8 : ℝ) ≤ x) :
    Tendsto (fun N : ℕ => F (a + (N : ℝ)) x) atTop (nhds (Real.sqrt 3 / (2 * Real.pi) * Hterm x)) := by
  have hpoly : Tendsto (fun N : ℕ =>
      (66 * x ^ 2 + (37 + 60 * (a + (N : ℝ))) * x + (4 + 26 * (a + (N : ℝ)))) / (a + (N : ℝ)))
      atTop (nhds (60 * x + 26)) := by
    have h : Tendsto (fun N : ℕ => (60 * x + 26) + (66 * x ^ 2 + 37 * x + 4) / (a + (N : ℝ)))
        atTop (nhds ((60 * x + 26) + 0)) :=
      (tendsto_const_nhds (x := 60 * x + 26)).add
        (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop a tendsto_natCast_atTop_atTop))
    simp only [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil (|a| + 2))] with N hN
    have haN : 1 < a + (N : ℝ) := by
      have h2 : |a| + 2 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
      linarith [neg_abs_le a]
    field_simp [haN.ne']
    ring
  have hmul := hpoly.mul (tendsto_U_shift_mul (a := a) hx)
  have hlim : (60 * x + 26) * (Real.sqrt 3 / (2 * Real.pi) *
      (Real.Gamma (3 * x + 1) / (Real.Gamma (x + 1) * Real.Gamma (2 * x + 2))) * (8 / 729 : ℝ) ^ x) =
      Real.sqrt 3 / (2 * Real.pi) * Hterm x := by unfold Hterm; ring
  rw [hlim] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil (|a| + 2))] with N hN
  have haN : 1 < a + (N : ℝ) := by
    have h2 : |a| + 2 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
    linarith [neg_abs_le a]
  unfold F
  field_simp [haN.ne']

/-- Master WZ identity for all `a ≥ -1/10` and `b ∈ [-1/8, 1/8]`:
`∑' k, F a (k + b) = (√3 / (2π)) * ∑' k, Hterm (k + b) + ∑' n, G (a + n) b`. -/
private lemma master_wz_identity {a b : ℝ} (ha : -(1 / 10 : ℝ) ≤ a) (hb : -(1 / 8 : ℝ) ≤ b) :
    (∑' k : ℕ, F a ((k : ℝ) + b)) =
      Real.sqrt 3 / (2 * Real.pi) * (∑' k : ℕ, Hterm ((k : ℝ) + b)) +
      (∑' n : ℕ, G (a + (n : ℝ)) b) := by
  -- 1. Boundedness of `U (a + N) b * (a + N)` and `U (a + N) (1 + b) * (a + N)`
  have hbdd0 : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ N : ℕ, 1 ≤ N → U (a + (N : ℝ)) b * (a + (N : ℝ)) ≤ M0 := by
    obtain ⟨C, hC⟩ := (tendsto_U_shift_mul (a := a) hb).isBoundedUnder_le
    rw [Filter.eventually_map, Filter.eventually_atTop] at hC
    obtain ⟨N0, hN0⟩ := hC
    let S := (Finset.range (N0 + 1)).image (fun N : ℕ => U (a + (N : ℝ)) b * (a + (N : ℝ)))
    refine ⟨max 0 (max C (S.sup' ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ N0))⟩ id)),
      le_max_left _ _, fun N _ => ?_⟩
    by_cases h : N0 ≤ N
    · exact (hN0 N h).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
      have hmem : N ∈ Finset.range (N0 + 1) := Finset.mem_range.mpr (by omega)
      exact Finset.le_sup' id (Finset.mem_image_of_mem (fun N : ℕ => U (a + (N : ℝ)) b * (a + (N : ℝ))) hmem)
  have hbdd1 : ∃ M1 : ℝ, 0 ≤ M1 ∧ ∀ N : ℕ, 1 ≤ N → U (a + (N : ℝ)) (1 + b) * (a + (N : ℝ)) ≤ M1 := by
    obtain ⟨C, hC⟩ := (tendsto_U_shift_mul (a := a) (by linarith : -(1 / 8 : ℝ) ≤ 1 + b)).isBoundedUnder_le
    rw [Filter.eventually_map, Filter.eventually_atTop] at hC
    obtain ⟨N0, hN0⟩ := hC
    let S := (Finset.range (N0 + 1)).image (fun N : ℕ => U (a + (N : ℝ)) (1 + b) * (a + (N : ℝ)))
    refine ⟨max 0 (max C (S.sup' ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ N0))⟩ id)),
      le_max_left _ _, fun N _ => ?_⟩
    by_cases h : N0 ≤ N
    · exact (hN0 N h).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
      have hmem : N ∈ Finset.range (N0 + 1) := Finset.mem_range.mpr (by omega)
      exact Finset.le_sup' id (Finset.mem_image_of_mem (fun N : ℕ => U (a + (N : ℝ)) (1 + b) * (a + (N : ℝ))) hmem)
  obtain ⟨M0, hM0_nn, hM0⟩ := hbdd0
  obtain ⟨M1, hM1_nn, hM1⟩ := hbdd1
  -- 2. Dominated convergence for `∑' k, F (a + N) (k + b)` as `N → ∞`
  set M := max M0 ((3 / 2 : ℝ) * M1)
  have hM_nn : 0 ≤ M := le_trans hM0_nn (le_max_left _ _)
  set C := (140 * (|b| + 1) ^ 2 + 120 * (|b| + 1) + 40) * M
  have hlimF : Tendsto (fun N : ℕ => ∑' k : ℕ, F (a + (N : ℝ)) ((k : ℝ) + b)) atTop
      (nhds (∑' k : ℕ, Real.sqrt 3 / (2 * Real.pi) * Hterm ((k : ℝ) + b))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_poly_mul_geom (r := 2 / 3) (by norm_num) (by norm_num) 2).mul_left C)
      (fun k => tendsto_F_shift (by linarith [Nat.cast_nonneg (α := ℝ) k])) ?_
    filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (|a| + 2)))] with N hN k
    have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
    have haN : 1 < a + (N : ℝ) := by
      have h2 : |a| + 2 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hN)
      linarith [neg_abs_le a]
    have haN0 : 0 ≤ a + (N : ℝ) := by linarith
    have hU_le : U (a + (N : ℝ)) ((k : ℝ) + b) * (a + (N : ℝ)) ≤ M * (2 / 3 : ℝ) ^ k := by
      have hu := U_add_nat_le (a := a + (N : ℝ)) (b := b) (by linarith) hb k
      have hm := mul_le_mul_of_nonneg_right hu haN0
      have hmax : max (U (a + (N : ℝ)) b) ((3 / 2 : ℝ) * U (a + (N : ℝ)) (1 + b)) * (a + (N : ℝ)) ≤ M := by
        rw [max_mul_of_nonneg _ _ haN0]
        refine max_le_max (hM0 N hN1) ?_
        linarith [hM1 N hN1]
      calc U (a + (N : ℝ)) ((k : ℝ) + b) * (a + (N : ℝ))
          ≤ (max (U (a + (N : ℝ)) b) ((3 / 2 : ℝ) * U (a + (N : ℝ)) (1 + b)) * (a + (N : ℝ))) * (2 / 3 : ℝ) ^ k := by
            linarith
        _ ≤ M * (2 / 3 : ℝ) ^ k := mul_le_mul_of_nonneg_right hmax (by positivity)
    unfold F
    have hUpos := U_pos (a := a + (N : ℝ)) (x := (k : ℝ) + b) (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hUpos]
    have hpoly : |66 * ((k : ℝ) + b) ^ 2 + (37 + 60 * (a + (N : ℝ))) * ((k : ℝ) + b) + (4 + 26 * (a + (N : ℝ)))| ≤
        (140 * (|b| + 1) ^ 2 + 120 * (|b| + 1) + 40) * ((k + 1 : ℕ) : ℝ) ^ 2 * (a + (N : ℝ)) := by
      have hx : |(k : ℝ) + b| ≤ ((k + 1 : ℕ) : ℝ) * (|b| + 1) := by
        have hk_abs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
        have htri := abs_add_le (k : ℝ) b
        rw [hk_abs] at htri
        push_cast; nlinarith [abs_nonneg b, Nat.cast_nonneg (α := ℝ) k]
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      have hsq : |(k : ℝ) + b| ^ 2 ≤ (|b| + 1) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        have := mul_self_le_mul_self (abs_nonneg _) hx; nlinarith
      have htri1 := abs_add_le (66 * ((k : ℝ) + b) ^ 2 + (37 + 60 * (a + (N : ℝ))) * ((k : ℝ) + b)) (4 + 26 * (a + (N : ℝ)))
      have htri2 := abs_add_le (66 * ((k : ℝ) + b) ^ 2) ((37 + 60 * (a + (N : ℝ))) * ((k : ℝ) + b))
      rw [abs_of_pos (by linarith : 0 < 4 + 26 * (a + (N : ℝ)))] at htri1
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 66), abs_pow, abs_mul,
          abs_of_pos (by linarith : 0 < 37 + 60 * (a + (N : ℝ)))] at htri2
      have hkk : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hlin : |(k : ℝ) + b| ≤ (|b| + 1) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        nlinarith [abs_nonneg b, hx, hkk]
      have hconst : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      nlinarith [abs_nonneg b, abs_nonneg ((k : ℝ) + b)]
    have hmul := mul_le_mul_of_nonneg_right hpoly hUpos.le
    calc |66 * ((k : ℝ) + b) ^ 2 + (37 + 60 * (a + (N : ℝ))) * ((k : ℝ) + b) + (4 + 26 * (a + (N : ℝ)))| *
          U (a + (N : ℝ)) ((k : ℝ) + b)
        ≤ (140 * (|b| + 1) ^ 2 + 120 * (|b| + 1) + 40) * ((k + 1 : ℕ) : ℝ) ^ 2 *
          (U (a + (N : ℝ)) ((k : ℝ) + b) * (a + (N : ℝ))) := by linarith
      _ ≤ (140 * (|b| + 1) ^ 2 + 120 * (|b| + 1) + 40) * ((k + 1 : ℕ) : ℝ) ^ 2 * (M * (2 / 3 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hU_le (by positivity)
      _ = C * (((k + 1 : ℕ) : ℝ) ^ 2 * (2 / 3 : ℝ) ^ k) := by dsimp only [C]; ring
  rw [tsum_mul_left] at hlimF
  -- 3. Summability of `G (a + n) b`
  have hsumG : Summable (fun n : ℕ => G (a + (n : ℝ)) b) := by
    have hinvsq : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := by
      simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    set K := |27 * b * (2 * b + 1) * (3 * b + 1)| * M0 * 4
    refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ => K * (1 / ((n : ℝ) ^ 2)))
      (hinvsq.mul_left K) ?_
    filter_upwards [eventually_ge_atTop (max 2 (Nat.ceil (|a| + 2)))] with n hn
    have hn1 : 1 ≤ n := le_trans (by omega : 1 ≤ 2) (le_trans (le_max_left _ _) hn)
    have haN : (n : ℝ) / 2 ≤ a + (n : ℝ) := by
      have h2 : |a| + 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
      linarith [neg_abs_le a]
    have haNpos : 0 < a + (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
      linarith
    have hden : (n : ℝ) / 2 ≤ b + 2 * (a + (n : ℝ)) + 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
      linarith
    have hUpos := U_pos (by linarith : -(1 / 8 : ℝ) ≤ a + (n : ℝ)) hb
    have hUb : U (a + (n : ℝ)) b ≤ M0 / ((n : ℝ) / 2) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) / 2)]
      exact le_trans (mul_le_mul_of_nonneg_left haN hUpos.le) (hM0 n hn1)
    unfold G
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hUpos, abs_of_pos (by linarith : 0 < b + 2 * (a + (n : ℝ)) + 1)]
    have hdiv_le : |27 * b * (2 * b + 1) * (3 * b + 1)| / (b + 2 * (a + (n : ℝ)) + 1) ≤
        |27 * b * (2 * b + 1) * (3 * b + 1)| / ((n : ℝ) / 2) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
    have hmul := mul_le_mul hdiv_le hUb hUpos.le (by positivity)
    refine hmul.trans_eq ?_
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    dsimp only [K]; field_simp [hn_ne]; ring
  -- 4. Take `N → ∞` in `tsum_F_shift_nat`
  have hlim_rhs := hlimF.add hsumG.hasSum.tendsto_sum_nat
  have hconst : Tendsto (fun _ : ℕ => ∑' k : ℕ, F a ((k : ℝ) + b)) atTop
      (nhds (∑' k : ℕ, F a ((k : ℝ) + b))) := tendsto_const_nhds
  have hcongr : (fun N : ℕ => (∑' k : ℕ, F (a + (N : ℝ)) ((k : ℝ) + b)) +
      ∑ n ∈ Finset.range N, G (a + (n : ℝ)) b) = fun _ : ℕ => ∑' k : ℕ, F a ((k : ℝ) + b) := by
    ext N; exact (tsum_F_shift_nat ha hb N).symm
  rw [hcongr] at hlim_rhs
  exact tendsto_nhds_unique hconst hlim_rhs

/-- Corollary at `b = 0`: `∑' k, F a k` is independent of `a ≥ -1/10` and equals `(√3 / (2π)) ∑' k, Hterm k`. -/
private lemma tsum_F_eq_Hterm {a : ℝ} (ha : -(1 / 10 : ℝ) ≤ a) :
    (∑' k : ℕ, F a (k : ℝ)) = Real.sqrt 3 / (2 * Real.pi) * (∑' k : ℕ, Hterm (k : ℝ)) := by
  have h := master_wz_identity ha (by norm_num : -(1 / 8 : ℝ) ≤ (0 : ℝ))
  simp only [add_zero] at h
  have hG0 : ∀ n : ℕ, G (a + (n : ℝ)) 0 = 0 := fun n => by unfold G; ring
  simp only [hG0, tsum_zero, add_zero] at h
  exact h

/-! ### Section 3: Evaluating `∑' k, Hterm k = 27` and `60 * θW(8/729) + 26 * W(8/729) = -162 * log 2` -/

private noncomputable def aSeq (k : ℕ) : ℝ :=
  ((3 * k).choose k : ℝ) / (2 * (k : ℝ) + 1)

private lemma aSeq_zero : aSeq 0 = 1 := by simp [aSeq]

private lemma aSeq_pos (k : ℕ) : 0 < aSeq k := by
  unfold aSeq
  have hch : 0 < (3 * k).choose k := Nat.choose_pos (by omega)
  positivity

private lemma aSeq_eq_Gamma (k : ℕ) :
    aSeq k = Real.Gamma (3 * (k : ℝ) + 1) / (Real.Gamma ((k : ℝ) + 1) * Real.Gamma (2 * (k : ℝ) + 2)) := by
  unfold aSeq
  have h3k : Real.Gamma (3 * (k : ℝ) + 1) = ((3 * k).factorial : ℝ) := by
    rw [show 3 * (k : ℝ) + 1 = ((3 * k : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  have hk : Real.Gamma ((k : ℝ) + 1) = (k.factorial : ℝ) := Real.Gamma_nat_eq_factorial k
  have h2k1 : Real.Gamma (2 * (k : ℝ) + 2) = ((2 * k + 1).factorial : ℝ) := by
    rw [show 2 * (k : ℝ) + 2 = ((2 * k + 1 : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  rw [h3k, hk, h2k1]
  have hch : ((3 * k).choose k : ℝ) * (k.factorial : ℝ) * ((2 * k).factorial : ℝ) = ((3 * k).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 3 * k)
    rw [show 3 * k - k = 2 * k by omega] at h
    exact_mod_cast h
  have hfac : ((2 * k + 1).factorial : ℝ) = (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac, div_eq_div_iff (by positivity) (by positivity), ← hch]
  ring

private lemma aSeq_succ (k : ℕ) :
    2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) * aSeq (k + 1) =
      3 * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * aSeq k := by
  rw [aSeq_eq_Gamma, aSeq_eq_Gamma]
  have h3 : Real.Gamma (3 * ((k + 1 : ℕ) : ℝ) + 1) =
      (3 * (k : ℝ) + 3) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) * Real.Gamma (3 * (k : ℝ) + 1) := by
    rw [show 3 * ((k + 1 : ℕ) : ℝ) + 1 = (3 * (k : ℝ) + 3) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity),
        show 3 * (k : ℝ) + 3 = (3 * (k : ℝ) + 2) + 1 by ring, Real.Gamma_add_one (by positivity),
        show 3 * (k : ℝ) + 2 = (3 * (k : ℝ) + 1) + 1 by ring, Real.Gamma_add_one (by positivity)]
    ring
  have h1 : Real.Gamma (((k + 1 : ℕ) : ℝ) + 1) = ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1) := by
    rw [show ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 1 by push_cast; ring, Real.Gamma_add_one (by positivity)]
  have h2 : Real.Gamma (2 * ((k + 1 : ℕ) : ℝ) + 2) =
      (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * Real.Gamma (2 * (k : ℝ) + 2) := by
    rw [show 2 * ((k + 1 : ℕ) : ℝ) + 2 = (2 * (k : ℝ) + 3) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity),
        show 2 * (k : ℝ) + 3 = (2 * (k : ℝ) + 2) + 1 by ring, Real.Gamma_add_one (by positivity)]
    ring
  rw [h3, h1, h2]
  have hg1 : Real.Gamma ((k : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg2 : Real.Gamma (2 * (k : ℝ) + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hd1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hd2 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
  have hd3 : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
  field_simp [hg1, hg2, hd1, hd2, hd3]

private lemma aSeq_le_pow (k : ℕ) : aSeq k ≤ (27 / 4 : ℝ) ^ k := by
  induction k with
  | zero => simp [aSeq_zero]
  | succ k ih =>
    have hrec := aSeq_succ k
    have hden : (0 : ℝ) < 2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) := by positivity
    have hle : 3 * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) ≤
        (27 / 4 : ℝ) * (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 3)) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : 2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) * aSeq (k + 1) ≤
        2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) * ((27 / 4 : ℝ) ^ (k + 1)) := by
      rw [hrec, pow_succ']
      have := mul_le_mul hle ih (aSeq_pos k).le (by positivity)
      linarith
    exact le_of_mul_le_mul_left h1 hden

private noncomputable def hCoeff (k : ℕ) : ℝ :=
  3 * (harmonic (3 * k) : ℝ) - (harmonic k : ℝ) - 2 * (harmonic (2 * k + 1) : ℝ)

private lemma hCoeff_zero : hCoeff 0 = -2 := by
  unfold hCoeff
  simp [harmonic]

private lemma harmonic_le_nat (m : ℕ) : (0 : ℝ) ≤ (harmonic m : ℝ) ∧ (harmonic m : ℝ) ≤ (m : ℝ) := by
  induction m with
  | zero => simp [harmonic]
  | succ m ih =>
    rw [harmonic_succ]
    push_cast
    rw [← one_div]
    have h1 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    have h2 : 1 / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
    constructor <;> linarith

private lemma hCoeff_abs_le (k : ℕ) : |hCoeff k| ≤ 16 * ((k + 1 : ℕ) : ℝ) := by
  unfold hCoeff
  have h1 := harmonic_le_nat (3 * k)
  have h2 := harmonic_le_nat k
  have h3 := harmonic_le_nat (2 * k + 1)
  push_cast at h1 h3 ⊢
  rw [abs_le]
  constructor <;> linarith

private lemma hCoeff_succ (k : ℕ) :
    hCoeff (k + 1) - hCoeff k =
      3 / (3 * (k : ℝ) + 1) + 3 / (3 * (k : ℝ) + 2) - 1 / ((k : ℝ) + 1) - 2 / (2 * (k : ℝ) + 3) := by
  unfold hCoeff
  have h3 : (harmonic (3 * (k + 1)) : ℝ) = (harmonic (3 * k) : ℝ) +
      1 / (3 * (k : ℝ) + 1) + 1 / (3 * (k : ℝ) + 2) + 1 / (3 * (k : ℝ) + 3) := by
    rw [show 3 * (k + 1) = (3 * k + 2) + 1 by omega, harmonic_succ,
        show 3 * k + 2 = (3 * k + 1) + 1 by omega, harmonic_succ, harmonic_succ]
    push_cast; ring
  have h1 : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + 1 / ((k : ℝ) + 1) := by
    rw [harmonic_succ]; push_cast; ring
  have h2 : (harmonic (2 * (k + 1) + 1) : ℝ) = (harmonic (2 * k + 1) : ℝ) +
      1 / (2 * (k : ℝ) + 2) + 1 / (2 * (k : ℝ) + 3) := by
    rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, harmonic_succ,
        show 2 * k + 2 = (2 * k + 1) + 1 by omega, harmonic_succ]
    push_cast; ring
  rw [h3, h1, h2]
  have hd1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hd2 : 3 * (k : ℝ) + 3 = 3 * ((k : ℝ) + 1) := by ring
  have hd3 : 2 * (k : ℝ) + 2 = 2 * ((k : ℝ) + 1) := by ring
  rw [hd2, hd3]
  field_simp [hd1]
  ring

/-- Helper: a function with derivative `0` everywhere on `(a, b)` is constant on `(a, b)`. -/
private lemma const_on_Ioo_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x)
    {s t : ℝ} (hs : s ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b) : f s = f t := by
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => (0 : ℝ)) hlt
      (fun x hx => (hf x ⟨lt_of_lt_of_le hs.1 hx.1, lt_of_le_of_lt hx.2 ht.2⟩).continuousAt.continuousWithinAt)
      (fun x hx => hf x ⟨lt_trans hs.1 hx.1, lt_trans hx.2 ht.2⟩)
    have hne : t - s ≠ 0 := by linarith
    have h0 : (f t - f s) / (t - s) = 0 := hc.symm
    rw [div_eq_zero_iff] at h0
    rcases h0 with hft | hts
    · linarith
    · exact absurd hts hne
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => (0 : ℝ)) hgt
      (fun x hx => (hf x ⟨lt_of_lt_of_le ht.1 hx.1, lt_of_le_of_lt hx.2 hs.2⟩).continuousAt.continuousWithinAt)
      (fun x hx => hf x ⟨lt_trans ht.1 hx.1, lt_trans hx.2 hs.2⟩)
    have hne : s - t ≠ 0 := by linarith
    have h0 : (f s - f t) / (s - t) = 0 := hc.symm
    rw [div_eq_zero_iff] at h0
    rcases h0 with hfs | hst
    · linarith
    · exact absurd hst hne

/-- General derivative helper for power series `∑' k, c k * z ^ k` on `(-1/10, 1/10)`. -/
private lemma hasDerivAt_pseries {c : ℕ → ℝ} (C : ℝ) (d : ℕ) (hC : 0 ≤ C)
    (hc : ∀ k : ℕ, |c k| ≤ C * ((k + 1 : ℕ) : ℝ) ^ d * (27 / 4 : ℝ) ^ k)
    {z : ℝ} (hz : z ∈ Set.Ioo (-(1 / 10 : ℝ)) (1 / 10)) :
    HasDerivAt (fun t : ℝ => ∑' k : ℕ, c k * t ^ k)
      (∑' k : ℕ, c k * (k : ℝ) * z ^ (k - 1)) z := by
  have hr : (0 : ℝ) ≤ 27 / 40 := by norm_num
  have hr1 : (27 / 40 : ℝ) < 1 := by norm_num
  have hsum_u : Summable (fun k : ℕ => (10 * C) * (((k + 1 : ℕ) : ℝ) ^ (d + 1) * (27 / 40 : ℝ) ^ k)) :=
    (summable_poly_mul_geom hr hr1 (d + 1)).mul_left (10 * C)
  have hsum_0 : Summable (fun k : ℕ => c k * (0 : ℝ) ^ k) := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    have hk0 : k ≠ 0 := by simpa using hk
    rw [zero_pow hk0, mul_zero]
  have hder : ∀ (k : ℕ), ∀ y ∈ Set.Ioo (-(1 / 10 : ℝ)) (1 / 10),
      HasDerivAt (fun t : ℝ => c k * t ^ k) (c k * (k : ℝ) * y ^ (k - 1)) y := fun k y _ =>
    ((hasDerivAt_pow k y).const_mul (c k)).congr_deriv (by ring)
  have hbound : ∀ (k : ℕ), ∀ y ∈ Set.Ioo (-(1 / 10 : ℝ)) (1 / 10),
      ‖c k * (k : ℝ) * y ^ (k - 1)‖ ≤ (10 * C) * (((k + 1 : ℕ) : ℝ) ^ (d + 1) * (27 / 40 : ℝ) ^ k) := by
    intro k y hy
    have hyabs : |y| ≤ 1 / 10 := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
    have hkabs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hkabs, abs_pow]
    rcases k with _ | k
    · simp only [Nat.cast_zero, mul_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (by norm_num) hC) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hr _))
    · simp only [Nat.add_sub_cancel]
      have hk_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
      have hck := hc (k + 1)
      have hpow : |y| ^ k ≤ (1 / 10 : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg y) hyabs k
      have h1 : |c (k + 1)| * ((k + 1 : ℕ) : ℝ) ≤
          C * ((k + 1 + 1 : ℕ) : ℝ) ^ d * (27 / 4 : ℝ) ^ (k + 1) * ((k + 1 + 1 : ℕ) : ℝ) :=
        mul_le_mul hck hk1 hk_nn (mul_nonneg (mul_nonneg hC (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg (by norm_num) _))
      have h2 : |c (k + 1)| * ((k + 1 : ℕ) : ℝ) * |y| ^ k ≤
          C * ((k + 1 + 1 : ℕ) : ℝ) ^ d * (27 / 4 : ℝ) ^ (k + 1) * ((k + 1 + 1 : ℕ) : ℝ) * (1 / 10 : ℝ) ^ k :=
        mul_le_mul h1 hpow (pow_nonneg (abs_nonneg y) _)
          (mul_nonneg (mul_nonneg (mul_nonneg hC (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg (by norm_num) _)) (Nat.cast_nonneg _))
      refine h2.trans_eq ?_
      have h27 : (27 / 4 : ℝ) ^ (k + 1) * (1 / 10 : ℝ) ^ k = 10 * (27 / 40 : ℝ) ^ (k + 1) := by
        rw [show (27 / 40 : ℝ) = (27 / 4 : ℝ) * (1 / 10 : ℝ) by norm_num, mul_pow, pow_succ (1 / 10 : ℝ) k]
        ring
      calc C * ((k + 1 + 1 : ℕ) : ℝ) ^ d * (27 / 4 : ℝ) ^ (k + 1) * ((k + 1 + 1 : ℕ) : ℝ) * (1 / 10 : ℝ) ^ k
          = C * (((k + 1 + 1 : ℕ) : ℝ) ^ d * ((k + 1 + 1 : ℕ) : ℝ)) * ((27 / 4 : ℝ) ^ (k + 1) * (1 / 10 : ℝ) ^ k) := by ring
        _ = C * ((k + 1 + 1 : ℕ) : ℝ) ^ (d + 1) * (10 * (27 / 40 : ℝ) ^ (k + 1)) := by rw [← pow_succ, h27]
        _ = 10 * C * (((k + 1 + 1 : ℕ) : ℝ) ^ (d + 1) * (27 / 40 : ℝ) ^ (k + 1)) := by ring
  exact hasDerivAt_tsum_of_isPreconnected hsum_u isOpen_Ioo isPreconnected_Ioo hder hbound
    ⟨by norm_num, by norm_num⟩ hsum_0 hz

private lemma hasDerivAt_pseries_theta {c : ℕ → ℝ} (C : ℝ) (d : ℕ) (hC : 0 ≤ C)
    (hc : ∀ k : ℕ, |c k| ≤ C * ((k + 1 : ℕ) : ℝ) ^ d * (27 / 4 : ℝ) ^ k)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1 / 10) :
    HasDerivAt (fun t : ℝ => ∑' k : ℕ, c k * t ^ k)
      ((∑' k : ℕ, (k : ℝ) * c k * z ^ k) / z) z := by
  have h := hasDerivAt_pseries C d hC hc (show z ∈ Set.Ioo (-(1 / 10 : ℝ)) (1 / 10) from ⟨by linarith, hz1⟩)
  refine h.congr_deriv ?_
  rw [← tsum_div_const]
  refine tsum_congr fun k => ?_
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    field_simp [hz0.ne']

private lemma summable_pseries {c : ℕ → ℝ} (C : ℝ) (d : ℕ) (hC : 0 ≤ C)
    (hc : ∀ k : ℕ, |c k| ≤ C * ((k + 1 : ℕ) : ℝ) ^ d * (27 / 4 : ℝ) ^ k)
    {z : ℝ} (hz : |z| < 1 / 10) :
    Summable (fun k : ℕ => c k * z ^ k) := by
  refine Summable.of_norm_bounded
    ((summable_poly_mul_geom (r := 27 / 40) (by norm_num) (by norm_num) d).mul_left C) ?_
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hpow : |z| ^ k ≤ (1 / 10 : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg z) hz.le k
  have hmul := mul_le_mul (hc k) hpow (pow_nonneg (abs_nonneg z) _)
    (mul_nonneg (mul_nonneg hC (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg (by norm_num) _))
  refine hmul.trans_eq ?_
  rw [show (27 / 40 : ℝ) = (27 / 4 : ℝ) * (1 / 10 : ℝ) by norm_num, mul_pow]
  ring

private noncomputable def Y (z : ℝ) : ℝ := ∑' k : ℕ, aSeq k * z ^ k
private noncomputable def θY (z : ℝ) : ℝ := ∑' k : ℕ, (k : ℝ) * aSeq k * z ^ k
private noncomputable def θ2Y (z : ℝ) : ℝ := ∑' k : ℕ, (k : ℝ) ^ 2 * aSeq k * z ^ k

private noncomputable def W0 (z : ℝ) : ℝ := ∑' k : ℕ, aSeq k * hCoeff k * z ^ k
private noncomputable def θW0 (z : ℝ) : ℝ := ∑' k : ℕ, (k : ℝ) * aSeq k * hCoeff k * z ^ k
private noncomputable def θ2W0 (z : ℝ) : ℝ := ∑' k : ℕ, (k : ℝ) ^ 2 * aSeq k * hCoeff k * z ^ k

private noncomputable def W (z : ℝ) : ℝ := W0 z + Real.log z * Y z
private noncomputable def θW (z : ℝ) : ℝ := θW0 z + Y z + Real.log z * θY z
private noncomputable def θ2W (z : ℝ) : ℝ := θ2W0 z + 2 * θY z + Real.log z * θ2Y z

private lemma Y_zero : Y 0 = 1 := by
  unfold Y
  rw [tsum_eq_single 0]
  · simp [aSeq_zero]
  · intro k hk; rw [zero_pow hk, mul_zero]

private lemma θY_zero : θY 0 = 0 := by
  unfold θY
  rw [tsum_eq_single 0]
  · simp
  · intro k hk; rw [zero_pow hk, mul_zero]

private lemma W0_zero : W0 0 = -2 := by
  unfold W0
  rw [tsum_eq_single 0]
  · simp [aSeq_zero, hCoeff_zero]
  · intro k hk; rw [zero_pow hk, mul_zero]

private lemma θW0_zero : θW0 0 = 0 := by
  unfold θW0
  rw [tsum_eq_single 0]
  · simp
  · intro k hk; rw [zero_pow hk, mul_zero]

private lemma aSeq_poly_bound (d : ℕ) (k : ℕ) :
    |(k : ℝ) ^ d * aSeq k| ≤ 1 * ((k + 1 : ℕ) : ℝ) ^ d * (27 / 4 : ℝ) ^ k := by
  rw [one_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos (aSeq_pos k)]
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k) d)
    (aSeq_le_pow k) (aSeq_pos k).le (by positivity)

private lemma aSeq_hCoeff_poly_bound (d : ℕ) (k : ℕ) :
    |(k : ℝ) ^ d * aSeq k * hCoeff k| ≤ 16 * ((k + 1 : ℕ) : ℝ) ^ (d + 1) * (27 / 4 : ℝ) ^ k := by
  rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos (aSeq_pos k)]
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) d
  have h2 := aSeq_le_pow k
  have h3 := hCoeff_abs_le k
  have hm1 := mul_le_mul h1 h2 (aSeq_pos k).le (by positivity)
  have hm2 := mul_le_mul hm1 h3 (abs_nonneg _) (by positivity)
  refine hm2.trans_eq ?_
  rw [pow_succ]; ring

private lemma aSeq_bound0 (k : ℕ) : |aSeq k| ≤ 1 * ((k + 1 : ℕ) : ℝ) ^ 0 * (27 / 4 : ℝ) ^ k := by
  simpa only [pow_zero, one_mul] using aSeq_poly_bound 0 k

private lemma aSeq_bound1 (k : ℕ) : |(k : ℝ) * aSeq k| ≤ 1 * ((k + 1 : ℕ) : ℝ) ^ 1 * (27 / 4 : ℝ) ^ k := by
  simpa only [pow_one] using aSeq_poly_bound 1 k

private lemma aSeq_bound2 (k : ℕ) : |(k : ℝ) ^ 2 * aSeq k| ≤ 1 * ((k + 1 : ℕ) : ℝ) ^ 2 * (27 / 4 : ℝ) ^ k :=
  aSeq_poly_bound 2 k

private lemma aSeq_hCoeff_bound0 (k : ℕ) : |aSeq k * hCoeff k| ≤ 16 * ((k + 1 : ℕ) : ℝ) ^ 1 * (27 / 4 : ℝ) ^ k := by
  simpa only [pow_zero, one_mul] using aSeq_hCoeff_poly_bound 0 k

private lemma aSeq_hCoeff_bound1 (k : ℕ) : |(k : ℝ) * aSeq k * hCoeff k| ≤ 16 * ((k + 1 : ℕ) : ℝ) ^ 2 * (27 / 4 : ℝ) ^ k := by
  simpa only [pow_one] using aSeq_hCoeff_poly_bound 1 k

private lemma aSeq_hCoeff_bound2 (k : ℕ) : |(k : ℝ) ^ 2 * aSeq k * hCoeff k| ≤ 16 * ((k + 1 : ℕ) : ℝ) ^ 3 * (27 / 4 : ℝ) ^ k :=
  aSeq_hCoeff_poly_bound 2 k

private lemma continuousAt_Y_zero : ContinuousAt Y 0 :=
  (hasDerivAt_pseries 1 0 (by norm_num) aSeq_bound0
    (by norm_num : (0 : ℝ) ∈ Set.Ioo (-(1 / 10 : ℝ)) (1 / 10))).continuousAt

private lemma continuousAt_θY_zero : ContinuousAt θY 0 :=
  (hasDerivAt_pseries 1 1 (by norm_num) aSeq_bound1
    (by norm_num : (0 : ℝ) ∈ Set.Ioo (-(1 / 10 : ℝ)) (1 / 10))).continuousAt

private lemma continuousAt_W0_zero : ContinuousAt W0 0 :=
  (hasDerivAt_pseries 16 1 (by norm_num) aSeq_hCoeff_bound0
    (by norm_num : (0 : ℝ) ∈ Set.Ioo (-(1 / 10 : ℝ)) (1 / 10))).continuousAt

private lemma continuousAt_θW0_zero : ContinuousAt θW0 0 :=
  (hasDerivAt_pseries 16 2 (by norm_num) aSeq_hCoeff_bound1
    (by norm_num : (0 : ℝ) ∈ Set.Ioo (-(1 / 10 : ℝ)) (1 / 10))).continuousAt

private lemma hasDerivAt_Y {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1 / 10) :
    HasDerivAt Y (θY z / z) z :=
  hasDerivAt_pseries_theta 1 0 (by norm_num) aSeq_bound0 hz0 hz1

private lemma hasDerivAt_θY {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1 / 10) :
    HasDerivAt θY (θ2Y z / z) z := by
  have h := hasDerivAt_pseries_theta 1 1 (by norm_num) aSeq_bound1 hz0 hz1
  refine h.congr_deriv ?_
  unfold θ2Y
  congr 1
  exact tsum_congr fun k => by ring

private lemma hasDerivAt_W {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1 / 10) :
    HasDerivAt W (θW z / z) z := by
  have hW0 : HasDerivAt W0 (θW0 z / z) z := by
    have h := hasDerivAt_pseries_theta 16 1 (by norm_num) aSeq_hCoeff_bound0 hz0 hz1
    refine h.congr_deriv ?_
    unfold θW0
    congr 1
    exact tsum_congr fun k => by ring
  have hlogY : HasDerivAt (fun t => Real.log t * Y t) (z⁻¹ * Y z + Real.log z * (θY z / z)) z :=
    (Real.hasDerivAt_log hz0.ne').mul (hasDerivAt_Y hz0 hz1)
  have h : HasDerivAt W ((θW0 z / z) + (z⁻¹ * Y z + Real.log z * (θY z / z))) z := hW0.add hlogY
  refine h.congr_deriv ?_
  unfold θW
  field_simp [hz0.ne']
  ring

private lemma hasDerivAt_θW {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1 / 10) :
    HasDerivAt θW (θ2W z / z) z := by
  have hθW0 : HasDerivAt θW0 (θ2W0 z / z) z := by
    have h := hasDerivAt_pseries_theta 16 2 (by norm_num) aSeq_hCoeff_bound1 hz0 hz1
    refine h.congr_deriv ?_
    unfold θ2W0
    congr 1
    exact tsum_congr fun k => by ring
  have hlogθY : HasDerivAt (fun t => Real.log t * θY t) (z⁻¹ * θY z + Real.log z * (θ2Y z / z)) z :=
    (Real.hasDerivAt_log hz0.ne').mul (hasDerivAt_θY hz0 hz1)
  have h : HasDerivAt θW (((θ2W0 z / z) + (θY z / z)) + (z⁻¹ * θY z + Real.log z * (θ2Y z / z))) z :=
    (hθW0.add (hasDerivAt_Y hz0 hz1)).add hlogθY
  refine h.congr_deriv ?_
  unfold θ2W
  field_simp [hz0.ne']
  ring

private noncomputable def L_op (z u θu θ2u : ℝ) : ℝ :=
  (2 - 27 / 2 * z) * θ2u + (1 - 27 / 2 * z) * θu - 3 * z * u

private lemma L_op_Y {z : ℝ} (hz : |z| < 1 / 10) :
    L_op z (Y z) (θY z) (θ2Y z) = 0 := by
  have hs0 : Summable (fun k : ℕ => aSeq k * z ^ k) := summable_pseries 1 0 (by norm_num) aSeq_bound0 hz
  have hs1 : Summable (fun k : ℕ => (k : ℝ) * aSeq k * z ^ k) := summable_pseries 1 1 (by norm_num) aSeq_bound1 hz
  have hs2 : Summable (fun k : ℕ => (k : ℝ) ^ 2 * aSeq k * z ^ k) := summable_pseries 1 2 (by norm_num) aSeq_bound2 hz
  have hlhs : 2 * θ2Y z + θY z = ∑' k : ℕ, ((k : ℝ) * (2 * (k : ℝ) + 1) * aSeq k * z ^ k) := by
    unfold θ2Y θY
    rw [← tsum_mul_left, ← (hs2.mul_left 2).tsum_add hs1]
    refine tsum_congr fun k => by ring
  have hshift : (∑' k : ℕ, ((k : ℝ) * (2 * (k : ℝ) + 1) * aSeq k * z ^ k)) =
      ∑' k : ℕ, (((k : ℝ) + 1) * (2 * (k : ℝ) + 3) * aSeq (k + 1) * z ^ (k + 1)) := by
    have hsum : Summable (fun k : ℕ => (k : ℝ) * (2 * (k : ℝ) + 1) * aSeq k * z ^ k) :=
      ((hs2.mul_left 2).add hs1).congr fun k => by ring
    rw [hsum.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    refine tsum_congr fun k => by push_cast; ring
  have hrhs : (3 / 2 : ℝ) * z * (9 * θ2Y z + 9 * θY z + 2 * Y z) =
      ∑' k : ℕ, ((3 / 2 : ℝ) * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * aSeq k * z ^ (k + 1)) := by
    unfold θ2Y θY Y
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
        ← (hs2.mul_left 9).tsum_add (hs1.mul_left 9),
        ← ((hs2.mul_left 9).add (hs1.mul_left 9)).tsum_add (hs0.mul_left 2), ← tsum_mul_left]
    refine tsum_congr fun k => by rw [pow_succ]; ring
  have heq : 2 * θ2Y z + θY z = (3 / 2 : ℝ) * z * (9 * θ2Y z + 9 * θY z + 2 * Y z) := by
    rw [hlhs, hshift, hrhs]
    refine tsum_congr fun k => ?_
    have h1 : ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) * aSeq (k + 1) =
        (3 / 2 : ℝ) * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * aSeq k := by linarith [aSeq_succ k]
    rw [h1]
  unfold L_op
  linarith

private lemma L_op_W {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1 / 10) :
    L_op z (W z) (θW z) (θ2W z) = 1 := by
  have hz : |z| < 1 / 10 := by rw [abs_of_pos hz0]; exact hz1
  have hs0 := summable_pseries 1 0 (by norm_num) aSeq_bound0 hz
  have hs1 := summable_pseries 1 1 (by norm_num) aSeq_bound1 hz
  have hs2 := summable_pseries 1 2 (by norm_num) aSeq_bound2 hz
  have hw0 := summable_pseries 16 1 (by norm_num) aSeq_hCoeff_bound0 hz
  have hw1 := summable_pseries 16 2 (by norm_num) aSeq_hCoeff_bound1 hz
  have hw2 := summable_pseries 16 3 (by norm_num) aSeq_hCoeff_bound2 hz
  have hLY := L_op_Y hz
  have hsplit : L_op z (W z) (θW z) (θ2W z) =
      (2 * θ2W0 z + θW0 z + 4 * θY z + Y z) -
      (3 / 2 : ℝ) * z * (9 * θ2W0 z + 9 * θW0 z + 2 * W0 z + 18 * θY z + 9 * Y z) := by
    unfold L_op at hLY
    unfold L_op W θW θ2W
    calc (2 - 27 / 2 * z) * (θ2W0 z + 2 * θY z + Real.log z * θ2Y z) +
          (1 - 27 / 2 * z) * (θW0 z + Y z + Real.log z * θY z) - 3 * z * (W0 z + Real.log z * Y z)
        = (2 * θ2W0 z + θW0 z + 4 * θY z + Y z) -
          (3 / 2 : ℝ) * z * (9 * θ2W0 z + 9 * θW0 z + 2 * W0 z + 18 * θY z + 9 * Y z) +
          Real.log z * ((2 - 27 / 2 * z) * θ2Y z + (1 - 27 / 2 * z) * θY z - 3 * z * Y z) := by ring
      _ = (2 * θ2W0 z + θW0 z + 4 * θY z + Y z) -
          (3 / 2 : ℝ) * z * (9 * θ2W0 z + 9 * θW0 z + 2 * W0 z + 18 * θY z + 9 * Y z) := by rw [hLY]; ring
  have hlhs : 2 * θ2W0 z + θW0 z + 4 * θY z + Y z =
      ∑' k : ℕ, (((k : ℝ) * (2 * (k : ℝ) + 1) * hCoeff k + (4 * (k : ℝ) + 1)) * aSeq k * z ^ k) := by
    unfold θ2W0 θW0 θY Y
    rw [← tsum_mul_left, ← tsum_mul_left,
        ← (hw2.mul_left 2).tsum_add hw1,
        ← ((hw2.mul_left 2).add hw1).tsum_add (hs1.mul_left 4),
        ← (((hw2.mul_left 2).add hw1).add (hs1.mul_left 4)).tsum_add hs0]
    refine tsum_congr fun k => by ring
  have hsum_lhs : Summable (fun k : ℕ => ((k : ℝ) * (2 * (k : ℝ) + 1) * hCoeff k + (4 * (k : ℝ) + 1)) * aSeq k * z ^ k) :=
    (((hw2.mul_left 2).add hw1).add ((hs1.mul_left 4).add hs0)).congr fun k => by ring
  have hrhs : (3 / 2 : ℝ) * z * (9 * θ2W0 z + 9 * θW0 z + 2 * W0 z + 18 * θY z + 9 * Y z) =
      ∑' k : ℕ, (((3 / 2 : ℝ) * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * hCoeff k +
        (27 / 2 : ℝ) * (2 * (k : ℝ) + 1)) * aSeq k * z ^ (k + 1)) := by
    unfold θ2W0 θW0 W0 θY Y
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
        ← (hw2.mul_left 9).tsum_add (hw1.mul_left 9),
        ← ((hw2.mul_left 9).add (hw1.mul_left 9)).tsum_add (hw0.mul_left 2),
        ← (((hw2.mul_left 9).add (hw1.mul_left 9)).add (hw0.mul_left 2)).tsum_add (hs1.mul_left 18),
        ← ((((hw2.mul_left 9).add (hw1.mul_left 9)).add (hw0.mul_left 2)).add (hs1.mul_left 18)).tsum_add (hs0.mul_left 9),
        ← tsum_mul_left]
    refine tsum_congr fun k => by rw [pow_succ]; ring
  rw [hsplit, hlhs, hsum_lhs.tsum_eq_zero_add, hrhs]
  simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, mul_one, aSeq_zero]
  have htail : (∑' k : ℕ, (((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 1) * hCoeff (k + 1) +
        (4 * ((k + 1 : ℕ) : ℝ) + 1)) * aSeq (k + 1) * z ^ (k + 1)) =
      ∑' k : ℕ, (((3 / 2 : ℝ) * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * hCoeff k +
        (27 / 2 : ℝ) * (2 * (k : ℝ) + 1)) * aSeq k * z ^ (k + 1)) := by
    refine tsum_congr fun k => ?_
    have hrec := aSeq_succ k
    have hhc := hCoeff_succ k
    have ha1 : ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) * aSeq (k + 1) =
        (3 / 2 : ℝ) * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * aSeq k := by linarith
    have hdiff : ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) * aSeq (k + 1) * (hCoeff (k + 1) - hCoeff k) =
        ((27 / 2 : ℝ) * (2 * (k : ℝ) + 1) * aSeq k - (4 * (k : ℝ) + 5) * aSeq (k + 1)) := by
      rw [hhc]
      have hd1 : 3 * (k : ℝ) + 1 ≠ 0 := by positivity
      have hd2 : 3 * (k : ℝ) + 2 ≠ 0 := by positivity
      have hd3 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hd4 : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
      calc ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) * aSeq (k + 1) *
            (3 / (3 * (k : ℝ) + 1) + 3 / (3 * (k : ℝ) + 2) - 1 / ((k : ℝ) + 1) - 2 / (2 * (k : ℝ) + 3))
          = ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) * aSeq (k + 1) * (3 / (3 * (k : ℝ) + 1) + 3 / (3 * (k : ℝ) + 2)) -
            ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) * aSeq (k + 1) * (1 / ((k : ℝ) + 1) + 2 / (2 * (k : ℝ) + 3)) := by ring
        _ = (3 / 2 : ℝ) * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * aSeq k *
              (3 / (3 * (k : ℝ) + 1) + 3 / (3 * (k : ℝ) + 2)) -
            ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) * aSeq (k + 1) * (1 / ((k : ℝ) + 1) + 2 / (2 * (k : ℝ) + 3)) := by rw [ha1]
        _ = (27 / 2 : ℝ) * (2 * (k : ℝ) + 1) * aSeq k - (4 * (k : ℝ) + 5) * aSeq (k + 1) := by
              field_simp [hd1, hd2, hd3, hd4]; ring
    have hcoeff_eq : (((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 1) * hCoeff (k + 1) +
        (4 * ((k + 1 : ℕ) : ℝ) + 1)) * aSeq (k + 1) =
        ((3 / 2 : ℝ) * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * hCoeff k +
        (27 / 2 : ℝ) * (2 * (k : ℝ) + 1)) * aSeq k := by
      push_cast
      calc (((k : ℝ) + 1) * (2 * ((k : ℝ) + 1) + 1) * hCoeff (k + 1) + (4 * ((k : ℝ) + 1) + 1)) * aSeq (k + 1)
          = ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) * aSeq (k + 1) * (hCoeff (k + 1) - hCoeff k) +
            ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) * aSeq (k + 1) * hCoeff k + (4 * (k : ℝ) + 5) * aSeq (k + 1) := by ring
        _ = ((27 / 2 : ℝ) * (2 * (k : ℝ) + 1) * aSeq k - (4 * (k : ℝ) + 5) * aSeq (k + 1)) +
            ((3 / 2 : ℝ) * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * aSeq k) * hCoeff k +
            (4 * (k : ℝ) + 5) * aSeq (k + 1) := by rw [hdiff, ha1]
        _ = ((3 / 2 : ℝ) * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 2) * hCoeff k +
            (27 / 2 : ℝ) * (2 * (k : ℝ) + 1)) * aSeq k := by ring
    rw [hcoeff_eq]
  rw [htail]; ring

/-! ### Pullback along `z(y) = (y - 1) / y ^ 3` -/

private noncomputable def zMap (y : ℝ) : ℝ := (y - 1) / y ^ 3

private lemma zMap_mem {y : ℝ} (hy1 : 1 < y) (hy2 : y < 11 / 10) :
    0 < zMap y ∧ zMap y < 1 / 10 := by
  unfold zMap
  have hy3 : 1 < y ^ 3 := one_lt_pow₀ hy1 (by norm_num)
  constructor
  · exact div_pos (by linarith) (by positivity)
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

private lemma hasDerivAt_zMap {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt zMap ((3 - 2 * y) / y ^ 4) y := by
  unfold zMap
  have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 y := (hasDerivAt_id y).sub_const 1
  have h2 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * y ^ 2) y := by
    simpa using hasDerivAt_pow 3 y
  have h : HasDerivAt (fun t : ℝ => (t - 1) / t ^ 3) ((1 * y ^ 3 - (y - 1) * (3 * y ^ 2)) / (y ^ 3) ^ 2) y :=
    h1.div h2 (pow_ne_zero 3 hy)
  refine h.congr_deriv ?_
  field_simp [hy]
  ring

/-- Master ODE pullback: if `u, θu` satisfy `u' = θu / z` and `θu' = θ2u / z` on `(0, 1/10)`, then
`Q(y) = √((y-1)(y+3)) * ((3 - 2y) θu(z(y)) - (y - 1) u(z(y))) / y^2` satisfies
`Q'(y) = 2 * L_op (z(y)) (u(z(y))) (θu(z(y))) (θ2u(z(y))) / √((y - 1)(y + 3))` on `(1, 11/10)`. -/
private lemma ode_pullback {u θu θ2u : ℝ → ℝ}
    (hu : ∀ z, 0 < z → z < 1 / 10 → HasDerivAt u (θu z / z) z)
    (hθu : ∀ z, 0 < z → z < 1 / 10 → HasDerivAt θu (θ2u z / z) z)
    {y : ℝ} (hy1 : 1 < y) (hy2 : y < 11 / 10) :
    HasDerivAt (fun t => Real.sqrt ((t - 1) * (t + 3)) *
        ((3 - 2 * t) * θu (zMap t) - (t - 1) * u (zMap t)) / t ^ 2)
      (2 * L_op (zMap y) (u (zMap y)) (θu (zMap y)) (θ2u (zMap y)) /
        Real.sqrt ((y - 1) * (y + 3))) y := by
  obtain ⟨hz0, hz1⟩ := zMap_mem hy1 hy2
  have hy0 : y ≠ 0 := by linarith
  have hy1' : y - 1 ≠ 0 := by linarith
  have hz_der := hasDerivAt_zMap hy0
  have hu_comp : HasDerivAt (fun t => u (zMap t)) (θu (zMap y) * (3 - 2 * y) / (y * (y - 1))) y := by
    have h : HasDerivAt (fun t => u (zMap t)) ((θu (zMap y) / zMap y) * ((3 - 2 * y) / y ^ 4)) y :=
      (hu (zMap y) hz0 hz1).comp y hz_der
    refine h.congr_deriv ?_
    unfold zMap
    field_simp [hy0, hy1']
  have hθu_comp : HasDerivAt (fun t => θu (zMap t)) (θ2u (zMap y) * (3 - 2 * y) / (y * (y - 1))) y := by
    have h : HasDerivAt (fun t => θu (zMap t)) ((θ2u (zMap y) / zMap y) * ((3 - 2 * y) / y ^ 4)) y :=
      (hθu (zMap y) hz0 hz1).comp y hz_der
    refine h.congr_deriv ?_
    unfold zMap
    field_simp [hy0, hy1']
  have hrad_pos : 0 < (y - 1) * (y + 3) := mul_pos (by linarith) (by linarith)
  have hrad_der : HasDerivAt (fun t : ℝ => (t - 1) * (t + 3)) (2 * y + 2) y := by
    have h : HasDerivAt (fun t : ℝ => (t - 1) * (t + 3)) (1 * (y + 3) + (y - 1) * 1) y :=
      ((hasDerivAt_id y).sub_const 1).mul ((hasDerivAt_id y).add_const 3)
    exact h.congr_deriv (by ring)
  have hsqrt_der : HasDerivAt (fun t : ℝ => Real.sqrt ((t - 1) * (t + 3)))
      ((y + 1) / Real.sqrt ((y - 1) * (y + 3))) y := by
    have h := hrad_der.sqrt hrad_pos.ne'
    refine h.congr_deriv ?_
    have hsne : Real.sqrt ((y - 1) * (y + 3)) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
    field_simp [hsne]
  have hlin1 : HasDerivAt (fun t => (3 - 2 * t) * θu (zMap t))
      ((-2) * θu (zMap y) + (3 - 2 * y) * (θ2u (zMap y) * (3 - 2 * y) / (y * (y - 1)))) y := by
    have h3 : HasDerivAt (fun t : ℝ => 3 - 2 * t) (-2) y := by
      have h : HasDerivAt (fun t : ℝ => (3 : ℝ) - 2 * t) (0 - 2 * 1) y :=
        (hasDerivAt_const y (3 : ℝ)).sub ((hasDerivAt_id y).const_mul 2)
      exact h.congr_deriv (by ring)
    exact h3.mul hθu_comp
  have hlin2 : HasDerivAt (fun t => (t - 1) * u (zMap t))
      (1 * u (zMap y) + (y - 1) * (θu (zMap y) * (3 - 2 * y) / (y * (y - 1)))) y :=
    ((hasDerivAt_id y).sub_const 1).mul hu_comp
  have hbr_der : HasDerivAt (fun t => (3 - 2 * t) * θu (zMap t) - (t - 1) * u (zMap t)) _ y :=
    hlin1.sub hlin2
  have hnum_der : HasDerivAt (fun t => Real.sqrt ((t - 1) * (t + 3)) *
      ((3 - 2 * t) * θu (zMap t) - (t - 1) * u (zMap t))) _ y :=
    hsqrt_der.mul hbr_der
  have hden_der : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  have htot : HasDerivAt (fun t => Real.sqrt ((t - 1) * (t + 3)) *
      ((3 - 2 * t) * θu (zMap t) - (t - 1) * u (zMap t)) / t ^ 2) _ y :=
    hnum_der.div hden_der (pow_ne_zero 2 hy0)
  refine htot.congr_deriv ?_
  unfold L_op zMap
  set R := Real.sqrt ((y - 1) * (y + 3))
  have hRpos : 0 < R := Real.sqrt_pos.mpr hrad_pos
  have hRsq : R ^ 2 = (y - 1) * (y + 3) := Real.sq_sqrt hrad_pos.le
  field_simp [hRpos.ne', hy0, hy1']
  rw [show R ^ 2 = (y - 1) * (y + 3) from hRsq]
  ring

private lemma hasDerivAt_div_y_from_Q {u θu : ℝ → ℝ}
    (hu : ∀ z, 0 < z → z < 1 / 10 → HasDerivAt u (θu z / z) z)
    {y : ℝ} (hy1 : 1 < y) (hy2 : y < 11 / 10) :
    HasDerivAt (fun t => u (zMap t) / t)
      (((3 - 2 * y) * θu (zMap y) - (y - 1) * u (zMap y)) / (y ^ 2 * (y - 1))) y := by
  obtain ⟨hz0, hz1⟩ := zMap_mem hy1 hy2
  have hy0 : y ≠ 0 := by linarith
  have hy1' : y - 1 ≠ 0 := by linarith
  have hu_comp : HasDerivAt (fun t => u (zMap t)) (θu (zMap y) * (3 - 2 * y) / (y * (y - 1))) y := by
    have h : HasDerivAt (fun t => u (zMap t)) ((θu (zMap y) / zMap y) * ((3 - 2 * y) / y ^ 4)) y :=
      (hu (zMap y) hz0 hz1).comp y (hasDerivAt_zMap hy0)
    refine h.congr_deriv ?_
    unfold zMap; field_simp [hy0, hy1']
  have h : HasDerivAt (fun t => u (zMap t) / t)
      ((θu (zMap y) * (3 - 2 * y) / (y * (y - 1)) * y - u (zMap y) * 1) / y ^ 2) y :=
    hu_comp.div (hasDerivAt_id y) hy0
  refine h.congr_deriv ?_
  field_simp [hy0, hy1']

/-- Exact algebraic evaluation of `Y` and `θY` on `z(y)` for `y ∈ (1, 11/10)`. -/
private lemma Y_and_θY_eq {y : ℝ} (hy1 : 1 < y) (hy2 : y < 11 / 10) :
    Y (zMap y) = y ∧ θY (zMap y) = y * (y - 1) / (3 - 2 * y) := by
  let QY : ℝ → ℝ := fun t => Real.sqrt ((t - 1) * (t + 3)) *
    ((3 - 2 * t) * θY (zMap t) - (t - 1) * Y (zMap t)) / t ^ 2
  have hQY_deriv : ∀ t ∈ Set.Ioo (1 : ℝ) (11 / 10), HasDerivAt QY 0 t := by
    intro t ht
    have h := ode_pullback (fun z h0 h1 => hasDerivAt_Y h0 h1) (fun z h0 h1 => hasDerivAt_θY h0 h1) ht.1 ht.2
    obtain ⟨hz0, hz1⟩ := zMap_mem ht.1 ht.2
    have hL : L_op (zMap t) (Y (zMap t)) (θY (zMap t)) (θ2Y (zMap t)) = 0 :=
      L_op_Y (by rw [abs_of_pos hz0]; exact hz1)
    rw [hL, mul_zero, zero_div] at h
    exact h
  have hz_tend : Tendsto zMap (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have h : ContinuousAt zMap 1 := ((continuousAt_id.sub continuousAt_const).div
      (continuousAt_id.pow 3) (by norm_num))
    have h1 : zMap 1 = 0 := by unfold zMap; norm_num
    rw [← h1]; exact h.tendsto.mono_left nhdsWithin_le_nhds
  have hY_lim : Tendsto (fun t => Y (zMap t)) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
    have h := continuousAt_Y_zero.tendsto.comp hz_tend
    rwa [Y_zero] at h
  have hθY_lim : Tendsto (fun t => θY (zMap t)) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have h := continuousAt_θY_zero.tendsto.comp hz_tend
    rwa [θY_zero] at h
  have hid : Tendsto (fun t : ℝ => t) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hQY_zero_lim : Tendsto QY (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have hsq : Tendsto (fun t : ℝ => Real.sqrt ((t - 1) * (t + 3))) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
      have h := ((hid.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul
        (hid.add (tendsto_const_nhds (x := (3 : ℝ))))).sqrt
      simpa using h
    have hbr : Tendsto (fun t => (3 - 2 * t) * θY (zMap t) - (t - 1) * Y (zMap t))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
      have h := (((tendsto_const_nhds (x := (3 : ℝ))).sub (hid.const_mul 2)).mul hθY_lim).sub
        ((hid.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul hY_lim)
      simpa using h
    have htot := (hsq.mul hbr).div (hid.pow 2) (by norm_num)
    rw [zero_mul, one_pow, div_one] at htot
    exact htot
  have hQY_eq_zero : ∀ t ∈ Set.Ioo (1 : ℝ) (11 / 10), QY t = 0 := by
    intro t ht
    have hconst : ∀ s ∈ Set.Ioo (1 : ℝ) (11 / 10), QY s = QY t :=
      fun s hs => const_on_Ioo_of_hasDerivAt_zero hQY_deriv hs ht
    have hlim_c : Tendsto QY (nhdsWithin 1 (Set.Ioi 1)) (nhds (QY t)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 11 / 10)] with s hs
      exact (hconst s hs).symm
    exact tendsto_nhds_unique hlim_c hQY_zero_lim
  have hrel : ∀ t ∈ Set.Ioo (1 : ℝ) (11 / 10), (3 - 2 * t) * θY (zMap t) - (t - 1) * Y (zMap t) = 0 := by
    intro t ht
    have h0 := hQY_eq_zero t ht
    dsimp only [QY] at h0
    have hR : Real.sqrt ((t - 1) * (t + 3)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (by linarith [ht.1]) (by linarith [ht.1]))).ne'
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [ht.1])
    rw [div_eq_zero_iff, mul_eq_zero] at h0
    rcases h0 with (hR0 | hbr) | ht0
    · exact absurd hR0 hR
    · exact hbr
    · exact absurd ht0 ht2
  have hv_deriv : ∀ t ∈ Set.Ioo (1 : ℝ) (11 / 10), HasDerivAt (fun s => Y (zMap s) / s) 0 t := by
    intro t ht
    have h := hasDerivAt_div_y_from_Q (fun z h0 h1 => hasDerivAt_Y h0 h1) ht.1 ht.2
    rw [hrel t ht, zero_div] at h
    exact h
  have hv_lim : Tendsto (fun t => Y (zMap t) / t) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
    have h := hY_lim.div hid (by norm_num)
    rw [div_one] at h
    exact h
  have hv_eq : Y (zMap y) / y = 1 := by
    have hconst : ∀ s ∈ Set.Ioo (1 : ℝ) (11 / 10), Y (zMap s) / s = Y (zMap y) / y :=
      fun s hs => const_on_Ioo_of_hasDerivAt_zero hv_deriv hs ⟨hy1, hy2⟩
    have hlim_c : Tendsto (fun s => Y (zMap s) / s) (nhdsWithin 1 (Set.Ioi 1)) (nhds (Y (zMap y) / y)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 11 / 10)] with s hs
      exact (hconst s hs).symm
    exact tendsto_nhds_unique hlim_c hv_lim
  have hY : Y (zMap y) = y := by
    have hy0 : y ≠ 0 := by linarith
    rwa [div_eq_one_iff_eq hy0] at hv_eq
  refine ⟨hY, ?_⟩
  have hr := hrel y ⟨hy1, hy2⟩
  rw [hY] at hr
  have h32 : 3 - 2 * y ≠ 0 := by linarith
  rw [eq_div_iff h32]; linarith

/-- The algebraic point `y₀ = 9(√6 - 2)/4` with `z(y₀) = 8/729`. -/
private noncomputable def y0 : ℝ := 9 * (Real.sqrt 6 - 2) / 4

private lemma y0_props :
    1 < y0 ∧ y0 < 11 / 10 ∧ 8 * y0 ^ 2 + 72 * y0 - 81 = 0 ∧ zMap y0 = 8 / 729 := by
  have hrt6_lo : (2445 / 1000 : ℝ) < Real.sqrt 6 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hrt6_hi : Real.sqrt 6 < (245 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hy1 : 1 < y0 := by unfold y0; linarith
  have hy2 : y0 < 11 / 10 := by unfold y0; linarith
  have hquad : 8 * y0 ^ 2 + 72 * y0 - 81 = 0 := by
    unfold y0; nlinarith [hsq6]
  have hcubic : 8 * y0 ^ 3 - 729 * y0 + 729 = 0 := by
    have : 8 * y0 ^ 3 - 729 * y0 + 729 = (y0 - 9) * (8 * y0 ^ 2 + 72 * y0 - 81) := by ring
    rw [this, hquad, mul_zero]
  have hz : zMap y0 = 8 / 729 := by
    unfold zMap
    have hy3 : y0 ^ 3 ≠ 0 := pow_ne_zero 3 (by linarith)
    rw [div_eq_div_iff hy3 (by norm_num)]
    linarith
  exact ⟨hy1, hy2, hquad, hz⟩

/-- Evaluation of `∑' k, Hterm k = 27` (immediately proving Identity 1 and Identity 2!). -/
private lemma tsum_Hterm_eq_27 : (∑' k : ℕ, Hterm (k : ℝ)) = 27 := by
  have hz : |(8 / 729 : ℝ)| < 1 / 10 := by norm_num
  have hs0 := summable_pseries 1 0 (by norm_num) aSeq_bound0 hz
  have hs1 := summable_pseries 1 1 (by norm_num) aSeq_bound1 hz
  have heq : (∑' k : ℕ, Hterm (k : ℝ)) = 60 * θY (8 / 729) + 26 * Y (8 / 729) := by
    unfold θY Y
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hs1.mul_left 60).tsum_add (hs0.mul_left 26)]
    refine tsum_congr fun k => ?_
    unfold Hterm
    rw [← aSeq_eq_Gamma k, Real.rpow_natCast]
    ring
  rw [heq]
  obtain ⟨hy1, hy2, hquad, hz0⟩ := y0_props
  obtain ⟨hY, hθY⟩ := Y_and_θY_eq hy1 hy2
  rw [← hz0, hY, hθY]
  have h32 : 3 - 2 * y0 ≠ 0 := by linarith
  have h1 : (60 * (y0 * (y0 - 1) / (3 - 2 * y0)) + 26 * y0) * (3 - 2 * y0) = 27 * (3 - 2 * y0) := by
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ h32]
    linarith [hquad]
  exact mul_right_cancel₀ h32 h1

/-! ### Exact evaluation of `W` and `θW` at `z₀ = 8 / 729` -/

private noncomputable def s2 (y : ℝ) : ℝ := (y + 1 + Real.sqrt ((y - 1) * (y + 3))) / 2

private lemma s2_props {y : ℝ} (hy1 : 1 < y) :
    1 < s2 y ∧ (s2 y - 1) ^ 2 = (y - 1) * s2 y ∧
    HasDerivAt s2 (s2 y / Real.sqrt ((y - 1) * (y + 3))) y := by
  have hrad : 0 < (y - 1) * (y + 3) := mul_pos (by linarith) (by linarith)
  have hR : 0 < Real.sqrt ((y - 1) * (y + 3)) := Real.sqrt_pos.mpr hrad
  have hRsq : (Real.sqrt ((y - 1) * (y + 3))) ^ 2 = (y - 1) * (y + 3) := Real.sq_sqrt hrad.le
  have hs1 : 1 < s2 y := by unfold s2; linarith
  have hsq : (s2 y - 1) ^ 2 = (y - 1) * s2 y := by
    unfold s2
    nlinarith [hRsq]
  have hder : HasDerivAt s2 (s2 y / Real.sqrt ((y - 1) * (y + 3))) y := by
    unfold s2
    have hrad_der : HasDerivAt (fun t : ℝ => (t - 1) * (t + 3)) (2 * y + 2) y := by
      have h : HasDerivAt (fun t : ℝ => (t - 1) * (t + 3)) (1 * (y + 3) + (y - 1) * 1) y :=
        ((hasDerivAt_id y).sub_const 1).mul ((hasDerivAt_id y).add_const 3)
      exact h.congr_deriv (by ring)
    have hsqrt_der : HasDerivAt (fun t : ℝ => Real.sqrt ((t - 1) * (t + 3)))
        ((y + 1) / Real.sqrt ((y - 1) * (y + 3))) y := by
      have h := hrad_der.sqrt hrad.ne'
      refine h.congr_deriv ?_
      field_simp [hR.ne']
    have h : HasDerivAt (fun t : ℝ => (t + 1 + Real.sqrt ((t - 1) * (t + 3))) / 2)
        ((1 + (y + 1) / Real.sqrt ((y - 1) * (y + 3))) / 2) y :=
      (((hasDerivAt_id y).add_const 1).add hsqrt_der).div_const 2
    refine h.congr_deriv ?_
    field_simp [hR.ne']
    ring
  exact ⟨hs1, hsq, hder⟩

private noncomputable def Vex (y : ℝ) : ℝ :=
  Real.log (y - 1) - Real.log (s2 y) - 2 * Real.log (s2 y) / (s2 y - 1)

private lemma hasDerivAt_Vex {y : ℝ} (hy1 : 1 < y) :
    HasDerivAt Vex (2 * Real.log (s2 y) / ((y - 1) * Real.sqrt ((y - 1) * (y + 3)))) y := by
  obtain ⟨hs1, hsq, hsder⟩ := s2_props hy1
  have hrad : 0 < (y - 1) * (y + 3) := mul_pos (by linarith) (by linarith)
  have hR : 0 < Real.sqrt ((y - 1) * (y + 3)) := Real.sqrt_pos.mpr hrad
  have hlog1 : HasDerivAt (fun t => Real.log (t - 1)) (1 / (y - 1)) y := by
    have h := ((hasDerivAt_id y).sub_const 1).log (by simp; linarith)
    exact h.congr_deriv (by simp [one_div])
  have hlogs2 : HasDerivAt (fun t => Real.log (s2 t)) (1 / Real.sqrt ((y - 1) * (y + 3))) y := by
    have h := hsder.log (by linarith)
    refine h.congr_deriv ?_
    have hsne : s2 y ≠ 0 := by linarith
    field_simp [hsne, hR.ne']
  have hquot : HasDerivAt (fun t => 2 * Real.log (s2 t) / (s2 t - 1))
      ((2 * (1 / Real.sqrt ((y - 1) * (y + 3))) * (s2 y - 1) -
        2 * Real.log (s2 y) * (s2 y / Real.sqrt ((y - 1) * (y + 3)))) / (s2 y - 1) ^ 2) y :=
    (hlogs2.const_mul 2).div (hsder.sub_const 1) (by linarith)
  have htot : HasDerivAt Vex
      (1 / (y - 1) - 1 / Real.sqrt ((y - 1) * (y + 3)) -
        (2 * (1 / Real.sqrt ((y - 1) * (y + 3))) * (s2 y - 1) -
          2 * Real.log (s2 y) * (s2 y / Real.sqrt ((y - 1) * (y + 3)))) / (s2 y - 1) ^ 2) y :=
    (hlog1.sub hlogs2).sub hquot
  refine htot.congr_deriv ?_
  have hy1' : y - 1 ≠ 0 := by linarith
  have hs1' : s2 y - 1 ≠ 0 := by linarith
  have hs0 : s2 y ≠ 0 := by linarith
  rw [hsq]
  field_simp [hy1', hR.ne', hs0]
  have hsq2 : (s2 y - 1) ^ 2 = (y - 1) * s2 y := hsq
  have hR_eq : Real.sqrt ((y - 1) * (y + 3)) = 2 * s2 y - (y + 1) := by unfold s2; ring
  rw [hR_eq]
  nlinarith [hsq2]

/-- Exact evaluation of `W` and `θW` at `z(y)` for `y ∈ (1, 11/10)`. -/
private lemma W_and_θW_eq {y : ℝ} (hy1 : 1 < y) (hy2 : y < 11 / 10) :
    W (zMap y) = y * Vex y ∧
    (3 - 2 * y) * θW (zMap y) - (y - 1) * W (zMap y) =
      2 * y ^ 2 * Real.log (s2 y) / Real.sqrt ((y - 1) * (y + 3)) := by
  let QW : ℝ → ℝ := fun t => Real.sqrt ((t - 1) * (t + 3)) *
    ((3 - 2 * t) * θW (zMap t) - (t - 1) * W (zMap t)) / t ^ 2
  have hQW_deriv : ∀ t ∈ Set.Ioo (1 : ℝ) (11 / 10),
      HasDerivAt (fun s => QW s - 2 * Real.log (s2 s)) 0 t := by
    intro t ht
    have h1 := ode_pullback (fun z h0 h1 => hasDerivAt_W h0 h1) (fun z h0 h1 => hasDerivAt_θW h0 h1) ht.1 ht.2
    obtain ⟨hz0, hz1⟩ := zMap_mem ht.1 ht.2
    rw [L_op_W hz0 hz1, mul_one] at h1
    obtain ⟨hs1, _, hsder⟩ := s2_props ht.1
    have h2 : HasDerivAt (fun s => 2 * Real.log (s2 s)) (2 / Real.sqrt ((t - 1) * (t + 3))) t := by
      have h := (hsder.log (by linarith)).const_mul 2
      refine h.congr_deriv ?_
      have hR : Real.sqrt ((t - 1) * (t + 3)) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos (by linarith [ht.1]) (by linarith [ht.1]))).ne'
      field_simp [hR, (by linarith : s2 t ≠ 0)]
    have hsub : HasDerivAt (fun s => QW s - 2 * Real.log (s2 s))
        (2 / Real.sqrt ((t - 1) * (t + 3)) - 2 / Real.sqrt ((t - 1) * (t + 3))) t :=
      h1.sub h2
    exact hsub.congr_deriv (sub_self _)
  have hz_tend : Tendsto zMap (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have h : ContinuousAt zMap 1 := ((continuousAt_id.sub continuousAt_const).div
      (continuousAt_id.pow 3) (by norm_num))
    have h1 : zMap 1 = 0 := by unfold zMap; norm_num
    rw [← h1]; exact h.tendsto.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun t : ℝ => t) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hs2_tend : Tendsto s2 (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
    unfold s2
    have h := ((hid.add (tendsto_const_nhds (x := (1 : ℝ)))).add
      (((hid.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul
        (hid.add (tendsto_const_nhds (x := (3 : ℝ))))).sqrt)).div_const 2
    simpa using h
  have hW0_lim : Tendsto (fun t => W0 (zMap t)) (nhdsWithin 1 (Set.Ioi 1)) (nhds (-2)) := by
    have h := continuousAt_W0_zero.tendsto.comp hz_tend
    rwa [W0_zero] at h
  have hθW0_lim : Tendsto (fun t => θW0 (zMap t)) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have h := continuousAt_θW0_zero.tendsto.comp hz_tend
    rwa [θW0_zero] at h
  have hY_lim : Tendsto (fun t => Y (zMap t)) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
    have h := continuousAt_Y_zero.tendsto.comp hz_tend
    rwa [Y_zero] at h
  have hQW_lim : Tendsto (fun t => QW t - 2 * Real.log (s2 t)) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have hlog_lim : Tendsto (fun t => 2 * Real.log (s2 t)) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
      have h := ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hs2_tend).const_mul 2
      simpa only [Function.comp_def, Real.log_one, mul_zero] using h
    have hQW0 : Tendsto QW (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
      have hsq : Tendsto (fun t : ℝ => Real.sqrt ((t - 1) * (t + 3))) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
        have h := ((hid.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul
          (hid.add (tendsto_const_nhds (x := (3 : ℝ))))).sqrt
        simpa using h
      have hbr : Tendsto (fun t => (3 - 2 * t) * (θW0 (zMap t) + Y (zMap t)) - (t - 1) * W0 (zMap t))
          (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
        have h := (((tendsto_const_nhds (x := (3 : ℝ))).sub (hid.const_mul 2)).mul (hθW0_lim.add hY_lim)).sub
          ((hid.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul hW0_lim)
        norm_num at h
        exact h
      have htot : Tendsto (fun t => Real.sqrt ((t - 1) * (t + 3)) *
            ((3 - 2 * t) * (θW0 (zMap t) + Y (zMap t)) - (t - 1) * W0 (zMap t)) / t ^ 2)
          (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
        have h := (hsq.mul hbr).div (hid.pow 2) (by norm_num)
        rw [zero_mul, one_pow, div_one] at h
        exact h
      refine htot.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 11 / 10)] with t ht
      obtain ⟨hY, hθY⟩ := Y_and_θY_eq ht.1 ht.2
      have h32 : 3 - 2 * t ≠ 0 := by linarith [ht.2]
      have hcancel : (3 - 2 * t) * θY (zMap t) - (t - 1) * Y (zMap t) = 0 := by
        rw [hY, hθY]; field_simp [h32]; ring
      dsimp only [QW]; unfold W θW
      have heq : (3 - 2 * t) * (θW0 (zMap t) + Y (zMap t) + Real.log (zMap t) * θY (zMap t)) -
          (t - 1) * (W0 (zMap t) + Real.log (zMap t) * Y (zMap t)) =
          (3 - 2 * t) * (θW0 (zMap t) + Y (zMap t)) - (t - 1) * W0 (zMap t) := by
        calc (3 - 2 * t) * (θW0 (zMap t) + Y (zMap t) + Real.log (zMap t) * θY (zMap t)) -
              (t - 1) * (W0 (zMap t) + Real.log (zMap t) * Y (zMap t))
            = (3 - 2 * t) * (θW0 (zMap t) + Y (zMap t)) - (t - 1) * W0 (zMap t) +
              Real.log (zMap t) * ((3 - 2 * t) * θY (zMap t) - (t - 1) * Y (zMap t)) := by ring
          _ = (3 - 2 * t) * (θW0 (zMap t) + Y (zMap t)) - (t - 1) * W0 (zMap t) := by rw [hcancel]; ring
      rw [heq]
    simpa only [sub_self] using hQW0.sub hlog_lim
  have hQW_eq : ∀ t ∈ Set.Ioo (1 : ℝ) (11 / 10), QW t = 2 * Real.log (s2 t) := by
    intro t ht
    have hconst : ∀ s ∈ Set.Ioo (1 : ℝ) (11 / 10),
        QW s - 2 * Real.log (s2 s) = QW t - 2 * Real.log (s2 t) :=
      fun s hs => const_on_Ioo_of_hasDerivAt_zero hQW_deriv hs ht
    have hlim_c : Tendsto (fun s => QW s - 2 * Real.log (s2 s)) (nhdsWithin 1 (Set.Ioi 1))
        (nhds (QW t - 2 * Real.log (s2 t))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 11 / 10)] with s hs
      exact (hconst s hs).symm
    linarith [tendsto_nhds_unique hlim_c hQW_lim]
  have hbr_eq : ∀ t ∈ Set.Ioo (1 : ℝ) (11 / 10),
      (3 - 2 * t) * θW (zMap t) - (t - 1) * W (zMap t) =
      2 * t ^ 2 * Real.log (s2 t) / Real.sqrt ((t - 1) * (t + 3)) := by
    intro t ht
    have h := hQW_eq t ht
    dsimp only [QW] at h
    have hR : Real.sqrt ((t - 1) * (t + 3)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (by linarith [ht.1]) (by linarith [ht.1]))).ne'
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [ht.1])
    rw [div_eq_iff ht2] at h
    rw [eq_div_iff hR]
    linarith
  -- Now prove `W (zMap t) / t - Vex t` has derivative 0 and limit 0 as `t → 1+`!
  have hdiff_deriv : ∀ t ∈ Set.Ioo (1 : ℝ) (11 / 10),
      HasDerivAt (fun s => W (zMap s) / s - Vex s) 0 t := by
    intro t ht
    have h1 := hasDerivAt_div_y_from_Q (fun z h0 h1 => hasDerivAt_W h0 h1) ht.1 ht.2
    rw [hbr_eq t ht] at h1
    have h2 := hasDerivAt_Vex ht.1
    have h : HasDerivAt (fun s => W (zMap s) / s - Vex s)
        ((2 * t ^ 2 * Real.log (s2 t) / Real.sqrt ((t - 1) * (t + 3))) / (t ^ 2 * (t - 1)) -
          2 * Real.log (s2 t) / ((t - 1) * Real.sqrt ((t - 1) * (t + 3)))) t := h1.sub h2
    refine h.congr_deriv ?_
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht1 : t - 1 ≠ 0 := by linarith [ht.1]
    have hR : Real.sqrt ((t - 1) * (t + 3)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (by linarith [ht.1]) (by linarith [ht.1]))).ne'
    field_simp [ht0, ht1, hR]
    ring
  have hdiff_lim : Tendsto (fun t => W (zMap t) / t - Vex t) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have hW0_div_lim : Tendsto (fun t => W0 (zMap t) / t) (nhdsWithin 1 (Set.Ioi 1)) (nhds (-2)) := by
      have h := hW0_lim.div hid (by norm_num)
      rw [div_one] at h
      exact h
    have hlogt : Tendsto (fun t => 3 * Real.log t) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
      simpa only [Function.comp_def, Real.log_one, mul_zero] using
        ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hid).const_mul 3
    have hlogs2 : Tendsto (fun t => Real.log (s2 t)) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hs2_tend
    have hquot : Tendsto (fun t => 2 * Real.log (s2 t) / (s2 t - 1)) (nhdsWithin 1 (Set.Ioi 1)) (nhds 2) := by
      have hslope : Tendsto (fun u : ℝ => Real.log u / (u - 1)) (nhdsWithin 1 {1}ᶜ) (nhds 1) := by
        have h := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0))
        rw [inv_one] at h
        refine h.congr fun u => ?_
        simp [slope_def_field]
      have hs2_ne : Tendsto s2 (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 1 {1}ᶜ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs2_tend ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (s2_props ht).1.ne'
      have h := (hslope.comp hs2_ne).const_mul 2
      simp only [Function.comp_def, mul_one] at h
      exact h.congr fun t => by ring
    have htot := ((hW0_div_lim.sub hlogt).add hlogs2).add hquot
    have hval : (-2 : ℝ) - 0 + 0 + 2 = 0 := by norm_num
    rw [hval] at htot
    refine htot.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 11 / 10)] with t ht
    obtain ⟨hY, _⟩ := Y_and_θY_eq ht.1 ht.2
    unfold W Vex
    rw [hY]
    have hlogz : Real.log (zMap t) = Real.log (t - 1) - 3 * Real.log t := by
      unfold zMap
      rw [Real.log_div (by linarith [ht.1]) (pow_ne_zero 3 (by linarith [ht.1])), Real.log_pow]
      push_cast; ring
    rw [hlogz]
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp [ht0]
    ring
  have hdiff_eq : W (zMap y) / y - Vex y = 0 := by
    have hconst : ∀ s ∈ Set.Ioo (1 : ℝ) (11 / 10),
        W (zMap s) / s - Vex s = W (zMap y) / y - Vex y :=
      fun s hs => const_on_Ioo_of_hasDerivAt_zero hdiff_deriv hs ⟨hy1, hy2⟩
    have hlim_c : Tendsto (fun s => W (zMap s) / s - Vex s) (nhdsWithin 1 (Set.Ioi 1))
        (nhds (W (zMap y) / y - Vex y)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 11 / 10)] with s hs
      exact (hconst s hs).symm
    exact tendsto_nhds_unique hlim_c hdiff_lim
  have hW : W (zMap y) = y * Vex y := by
    have hy0 : y ≠ 0 := by linarith
    have h1 : W (zMap y) / y = Vex y := by linarith
    rwa [div_eq_iff hy0, mul_comm] at h1
  exact ⟨hW, hbr_eq y ⟨hy1, hy2⟩⟩

/-- Exact evaluation of `60 * θW(8/729) + 26 * W(8/729) = -162 * log 2`! -/
private lemma eval_Hterm_deriv_sum :
    60 * θW (8 / 729) + 26 * W (8 / 729) = -162 * Real.log 2 := by
  obtain ⟨hy1, hy2, hquad, hz0⟩ := y0_props
  obtain ⟨hW, hbr⟩ := W_and_θW_eq hy1 hy2
  rw [← hz0]
  have hsq6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hrt6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hrt6_gt : (2 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hrad_val : Real.sqrt ((y0 - 1) * (y0 + 3)) = (18 - 7 * Real.sqrt 6) / 4 := by
    have hnonneg : 0 ≤ (18 - 7 * Real.sqrt 6) / 4 := by
      have : Real.sqrt 6 < 18 / 7 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    rw [Real.sqrt_eq_iff_eq_sq (mul_nonneg (by linarith) (by linarith)) hnonneg]
    unfold y0
    nlinarith [hsq6]
  have hs2_val : s2 y0 = (Real.sqrt 6 + 2) / 4 := by
    unfold s2
    rw [hrad_val]; unfold y0; ring
  have hs2_sub : s2 y0 - 1 = (Real.sqrt 6 - 2) / 4 := by
    rw [hs2_val]; ring
  have hs2_prod : s2 y0 * (s2 y0 - 1) = 1 / 8 := by
    rw [hs2_sub, hs2_val]; nlinarith [hsq6]
  have hlog_y0 : Real.log (y0 - 1) = Real.log (s2 y0 - 1) + Real.log (s2 y0 - 1) - Real.log (s2 y0) := by
    obtain ⟨hs1, hsq, _⟩ := s2_props hy1
    have h1 : y0 - 1 = (s2 y0 - 1) ^ 2 / s2 y0 := by
      rw [eq_div_iff (by linarith)]; linarith
    rw [h1, Real.log_div (pow_ne_zero 2 (by linarith)) (by linarith), Real.log_pow]
    push_cast; ring
  have hVex : Vex y0 = 2 * Real.log (s2 y0 - 1) - 2 * Real.log (s2 y0) - 2 * Real.log (s2 y0) / (s2 y0 - 1) := by
    unfold Vex; rw [hlog_y0]; ring
  have h32 : 3 - 2 * y0 ≠ 0 := by linarith
  have hθW : θW (zMap y0) = ((y0 - 1) * y0 * Vex y0 +
      2 * y0 ^ 2 * Real.log (s2 y0) / Real.sqrt ((y0 - 1) * (y0 + 3))) / (3 - 2 * y0) := by
    rw [hW] at hbr
    rw [eq_div_iff h32]
    linarith
  have hstep1 : 60 * θW (zMap y0) + 26 * W (zMap y0) =
      27 * Vex y0 + 120 * y0 ^ 2 * Real.log (s2 y0) / ((3 - 2 * y0) * Real.sqrt ((y0 - 1) * (y0 + 3))) := by
    rw [hW, hθW]
    have hR : Real.sqrt ((y0 - 1) * (y0 + 3)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))).ne'
    have h27' : 60 * (y0 - 1) * y0 + 26 * y0 * (3 - 2 * y0) = 27 * (3 - 2 * y0) := by linarith [hquad]
    have hmul : (60 * (((y0 - 1) * y0 * Vex y0 +
        2 * y0 ^ 2 * Real.log (s2 y0) / Real.sqrt ((y0 - 1) * (y0 + 3))) / (3 - 2 * y0)) +
        26 * (y0 * Vex y0)) * (3 - 2 * y0) =
        (27 * Vex y0 + 120 * y0 ^ 2 * Real.log (s2 y0) / ((3 - 2 * y0) * Real.sqrt ((y0 - 1) * (y0 + 3)))) *
        (3 - 2 * y0) := by
      rw [add_mul, mul_assoc 60, div_mul_cancel₀ _ h32, add_mul,
          show 120 * y0 ^ 2 * Real.log (s2 y0) / ((3 - 2 * y0) * Real.sqrt ((y0 - 1) * (y0 + 3))) * (3 - 2 * y0) =
            120 * y0 ^ 2 * Real.log (s2 y0) / Real.sqrt ((y0 - 1) * (y0 + 3)) by
              rw [mul_comm (3 - 2 * y0), div_mul_eq_div_div, div_mul_cancel₀ _ h32]]
      calc 60 * ((y0 - 1) * y0 * Vex y0 + 2 * y0 ^ 2 * Real.log (s2 y0) / Real.sqrt ((y0 - 1) * (y0 + 3))) +
            26 * (y0 * Vex y0) * (3 - 2 * y0)
          = (60 * (y0 - 1) * y0 + 26 * y0 * (3 - 2 * y0)) * Vex y0 +
            120 * y0 ^ 2 * Real.log (s2 y0) / Real.sqrt ((y0 - 1) * (y0 + 3)) := by ring
        _ = 27 * (3 - 2 * y0) * Vex y0 +
            120 * y0 ^ 2 * Real.log (s2 y0) / Real.sqrt ((y0 - 1) * (y0 + 3)) := by rw [h27']
        _ = 27 * Vex y0 * (3 - 2 * y0) +
            120 * y0 ^ 2 * Real.log (s2 y0) / Real.sqrt ((y0 - 1) * (y0 + 3)) := by ring
    exact mul_right_cancel₀ h32 hmul
  have hcoeff_s2 : 27 * (-2 - 2 / (s2 y0 - 1)) +
      120 * y0 ^ 2 / ((3 - 2 * y0) * Real.sqrt ((y0 - 1) * (y0 + 3))) = 54 := by
    rw [hrad_val, hs2_sub]
    have h32' : 3 - 2 * y0 = (24 - 9 * Real.sqrt 6) / 2 := by unfold y0; ring
    rw [h32']
    have hd1 : Real.sqrt 6 - 2 ≠ 0 := by linarith
    have hd2 : 18 - 7 * Real.sqrt 6 ≠ 0 := by
      have : Real.sqrt 6 < 18 / 7 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hd3 : 24 - 9 * Real.sqrt 6 ≠ 0 := by
      have : Real.sqrt 6 < 24 / 9 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    unfold y0
    have heq1 : 27 * (-2 - 2 / ((Real.sqrt 6 - 2) / 4)) = -270 - 108 * Real.sqrt 6 := by
      have hmul : 27 * (-2 - 2 / ((Real.sqrt 6 - 2) / 4)) * (Real.sqrt 6 - 2) =
          (-270 - 108 * Real.sqrt 6) * (Real.sqrt 6 - 2) := by
        rw [show 2 / ((Real.sqrt 6 - 2) / 4) = 8 / (Real.sqrt 6 - 2) by rw [div_div_eq_mul_div]; ring,
            mul_assoc 27, sub_mul, div_mul_cancel₀ _ hd1]
        nlinarith [hsq6]
      exact mul_right_cancel₀ hd1 hmul
    have heq2 : 120 * (9 * (Real.sqrt 6 - 2) / 4) ^ 2 /
        ((24 - 9 * Real.sqrt 6) / 2 * ((18 - 7 * Real.sqrt 6) / 4)) = 324 + 108 * Real.sqrt 6 := by
      have hden : (24 - 9 * Real.sqrt 6) / 2 * ((18 - 7 * Real.sqrt 6) / 4) ≠ 0 := by positivity
      rw [div_eq_iff hden]
      nlinarith [hsq6]
    rw [heq1, heq2]; ring
  rw [hstep1, hVex]
  have hcomb : 27 * (2 * Real.log (s2 y0 - 1) - 2 * Real.log (s2 y0) - 2 * Real.log (s2 y0) / (s2 y0 - 1)) +
      120 * y0 ^ 2 * Real.log (s2 y0) / ((3 - 2 * y0) * Real.sqrt ((y0 - 1) * (y0 + 3))) =
      54 * Real.log (s2 y0 - 1) +
      (27 * (-2 - 2 / (s2 y0 - 1)) + 120 * y0 ^ 2 / ((3 - 2 * y0) * Real.sqrt ((y0 - 1) * (y0 + 3)))) *
        Real.log (s2 y0) := by ring
  rw [hcomb, hcoeff_s2]
  have hlog_prod : 54 * Real.log (s2 y0 - 1) + 54 * Real.log (s2 y0) =
      54 * Real.log (s2 y0 * (s2 y0 - 1)) := by
    rw [Real.log_mul (by rw [hs2_val]; linarith) (by rw [hs2_sub]; linarith)]; ring
  rw [hlog_prod, hs2_prod]
  rw [show (1 / 8 : ℝ) = ((2 : ℝ) ^ 3)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
  push_cast; ring

/-! ### Section 4: Evaluating `∑' n, 27 / (2n + 1) * U n 0 = 81 * √3 * log 2 / π` -/

private lemma U_nat_zero (n : ℕ) :
    U (n : ℝ) 0 = ((3 * n).factorial : ℝ) / ((n.factorial : ℝ) ^ 3 * (27 : ℝ) ^ n) := by
  unfold U
  simp only [mul_zero, zero_add, Real.Gamma_one, Real.rpow_zero, Real.rpow_natCast, mul_one]
  have h3n : Real.Gamma (1 + 3 * (n : ℝ)) = ((3 * n).factorial : ℝ) := by
    rw [show 1 + 3 * (n : ℝ) = ((3 * n : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  have hn : Real.Gamma (1 + (n : ℝ)) = (n.factorial : ℝ) := by
    rw [add_comm, Real.Gamma_nat_eq_factorial]
  have h2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one, mul_one]
  have hG2n : Real.Gamma (1 + 2 * (n : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < 1 + 2 * (n : ℝ))).ne'
  rw [h3n, hn, h2]
  field_simp [hG2n]

private lemma U_nat_zero_succ (n : ℕ) :
    U ((n + 1 : ℕ) : ℝ) 0 =
      (3 * (n : ℝ) + 1) * (3 * (n : ℝ) + 2) / (9 * ((n : ℝ) + 1) ^ 2) * U (n : ℝ) 0 := by
  have h := U_shift_a (a := (n : ℝ)) (x := (0 : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
  push_cast
  rw [h]
  have hd1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hd2 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hd3 : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
  simp only [mul_zero, zero_add]
  congr 1
  field_simp [hd1, hd2, hd3]
  ring

private noncomputable def bSeq : ℕ → ℝ
  | 0 => 1
  | n + 1 => bSeq n * ((3 * (n : ℝ) + 1) * (3 * (n : ℝ) + 2)) / (9 * ((n : ℝ) + 1) * ((n : ℝ) + 3 / 2))

private noncomputable def wSeq : ℕ → ℝ
  | 0 => 1
  | n + 1 => wSeq n * (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)

private lemma bSeq_pos (n : ℕ) : 0 < bSeq n := by
  induction n with
  | zero => simp [bSeq]
  | succ n ih => unfold bSeq; positivity

private lemma bSeq_le_one (n : ℕ) : bSeq n ≤ 1 := by
  induction n with
  | zero => simp [bSeq]
  | succ n ih =>
    unfold bSeq
    rw [div_le_one (by positivity)]
    have hnum : (3 * (n : ℝ) + 1) * (3 * (n : ℝ) + 2) ≤ 9 * ((n : ℝ) + 1) * ((n : ℝ) + 3 / 2) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : bSeq n * ((3 * (n : ℝ) + 1) * (3 * (n : ℝ) + 2)) ≤ 1 * ((3 * (n : ℝ) + 1) * (3 * (n : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_right ih (by positivity)
    linarith

private lemma bSeq_mul_wSeq (n : ℕ) :
    bSeq n * wSeq n = U (n : ℝ) 0 / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero =>
    have h0 : U (0 : ℝ) 0 = 1 := by simpa using U_nat_zero 0
    simp [bSeq, wSeq, h0]
  | succ n ih =>
    rw [bSeq, wSeq, U_nat_zero_succ]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 3 / 2 ≠ 0 := by positivity
    have h3 : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
    have h4 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have h5 : 2 * ((n : ℝ) + 1) + 1 ≠ 0 := by positivity
    have hsplit : bSeq n * ((3 * (n : ℝ) + 1) * (3 * (n : ℝ) + 2)) / (9 * ((n : ℝ) + 1) * ((n : ℝ) + 3 / 2)) *
        (wSeq n * (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) =
        (bSeq n * wSeq n) *
        (((3 * (n : ℝ) + 1) * (3 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) /
          (9 * ((n : ℝ) + 1) * ((n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 2))) := by
      field_simp [h1, h2, h3]
    rw [hsplit, ih]
    field_simp [h1, h2, h3, h4, h5]
    ring

private lemma integral_sin_pow_even_half_pi (n : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * n) = (Real.pi / 2) * wSeq n := by
  induction n with
  | zero =>
    simp [wSeq]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, integral_sin_pow]
    simp only [Real.sin_zero, Real.cos_pi_div_two, zero_pow (Nat.succ_ne_zero _), zero_mul, mul_zero,
      sub_self, zero_div, zero_add]
    rw [ih, wSeq]
    push_cast
    ring

private lemma summable_U_nat_zero_div :
    Summable (fun n : ℕ => U (n : ℝ) 0 / (2 * (n : ℝ) + 1)) := by
  obtain ⟨C, hC⟩ := tendsto_trinomial_mul_nat.isBoundedUnder_le
  rw [Filter.eventually_map, Filter.eventually_atTop] at hC
  obtain ⟨N0, hN0⟩ := hC
  have hinvsq : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := by
    simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ => max C 1 * (1 / ((n : ℝ) ^ 2)))
    (hinvsq.mul_left (max C 1)) ?_
  filter_upwards [eventually_ge_atTop (max N0 1)] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hUpos : 0 < U (n : ℝ) 0 := U_pos (by linarith) (by norm_num)
  rw [Real.norm_eq_abs, abs_of_pos (div_pos hUpos (by positivity))]
  have hbn : U (n : ℝ) 0 * (n : ℝ) ≤ max C 1 := by
    rw [U_nat_zero]
    exact (hN0 n hnN).trans (le_max_left _ _)
  have hUle : U (n : ℝ) 0 ≤ max C 1 / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hbn
  calc U (n : ℝ) 0 / (2 * (n : ℝ) + 1)
      ≤ U (n : ℝ) 0 / (n : ℝ) := div_le_div_of_nonneg_left hUpos.le hn_pos (by linarith)
    _ ≤ (max C 1 / (n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hUle hn_pos.le
    _ = max C 1 * (1 / (n : ℝ) ^ 2) := by field_simp [hn_pos.ne']

private lemma summable_unit_pseries {c : ℕ → ℝ} (C : ℝ) (d : ℕ) (_hC : 0 ≤ C)
    (hc : ∀ n : ℕ, |c n| ≤ C * ((n + 1 : ℕ) : ℝ) ^ d) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => c n * x ^ n) := by
  refine Summable.of_norm_bounded
    ((summable_poly_mul_geom (r := |x|) (abs_nonneg x) hx d).mul_left C) ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have h := mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (abs_nonneg x) n)
  linarith

private lemma hasDerivAt_unit_pseries {c : ℕ → ℝ} (C : ℝ) (d : ℕ) (hC : 0 ≤ C)
    (hc : ∀ n : ℕ, |c n| ≤ C * ((n + 1 : ℕ) : ℝ) ^ d) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun t : ℝ => ∑' n : ℕ, c n * t ^ n)
      (∑' n : ℕ, ((n : ℝ) + 1) * c (n + 1) * x ^ n) x := by
  set r : ℝ := (|x| + 1) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith [abs_nonneg x]
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hx_mem : x ∈ Set.Ioo (-r) r := by
    have h1 : |x| < r := by dsimp only [r]; linarith
    exact abs_lt.mp h1
  have hsum_u : Summable (fun n : ℕ => (C / r) * (((n + 1 : ℕ) : ℝ) ^ (d + 1) * r ^ n)) :=
    (summable_poly_mul_geom hr_pos.le hr_lt (d + 1)).mul_left (C / r)
  have hsum_0 : Summable (fun n : ℕ => c n * (0 : ℝ) ^ n) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hn0 : n ≠ 0 := by simpa using hn
    rw [zero_pow hn0, mul_zero]
  have hder : ∀ (n : ℕ), ∀ y ∈ Set.Ioo (-r) r,
      HasDerivAt (fun t : ℝ => c n * t ^ n) (c n * (n : ℝ) * y ^ (n - 1)) y := fun n y _ =>
    ((hasDerivAt_pow n y).const_mul (c n)).congr_deriv (by ring)
  have hbound : ∀ (n : ℕ), ∀ y ∈ Set.Ioo (-r) r,
      ‖c n * (n : ℝ) * y ^ (n - 1)‖ ≤ (C / r) * (((n + 1 : ℕ) : ℝ) ^ (d + 1) * r ^ n) := by
    intro n y hy
    have hyabs : |y| ≤ r := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
    have hnabs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hnabs, abs_pow]
    rcases n with _ | n
    · simp only [Nat.cast_zero, mul_zero, zero_mul]
      exact mul_nonneg (div_nonneg hC hr_pos.le) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hr_pos.le _))
    · simp only [Nat.add_sub_cancel]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (n + 1)
      have hcn := hc (n + 1)
      have hpow : |y| ^ n ≤ r ^ n := pow_le_pow_left₀ (abs_nonneg y) hyabs n
      have h1 : |c (n + 1)| * ((n + 1 : ℕ) : ℝ) ≤
          C * ((n + 1 + 1 : ℕ) : ℝ) ^ d * ((n + 1 + 1 : ℕ) : ℝ) :=
        mul_le_mul hcn hn1 (Nat.cast_nonneg _) (mul_nonneg hC (pow_nonneg (Nat.cast_nonneg _) _))
      have h2 : |c (n + 1)| * ((n + 1 : ℕ) : ℝ) * |y| ^ n ≤
          C * ((n + 1 + 1 : ℕ) : ℝ) ^ d * ((n + 1 + 1 : ℕ) : ℝ) * r ^ n :=
        mul_le_mul h1 hpow (pow_nonneg (abs_nonneg y) _)
          (mul_nonneg (mul_nonneg hC (pow_nonneg (Nat.cast_nonneg _) _)) (Nat.cast_nonneg _))
      refine h2.trans_eq ?_
      rw [pow_succ r n, pow_succ ((n + 1 + 1 : ℕ) : ℝ) d]
      field_simp [hr_pos.ne']
  have h := hasDerivAt_tsum_of_isPreconnected hsum_u isOpen_Ioo isPreconnected_Ioo hder hbound
    ⟨by linarith, hr_pos⟩ hsum_0 hx_mem
  refine h.congr_deriv ?_
  have hsum_d : Summable (fun n : ℕ => c n * (n : ℝ) * x ^ (n - 1)) :=
    Summable.of_norm_bounded hsum_u (fun n => hbound n x hx_mem)
  rw [hsum_d.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
  refine tsum_congr fun n => ?_
  simp only [Nat.add_sub_cancel]
  push_cast; ring

private noncomputable def hFun (x : ℝ) : ℝ := ∑' n : ℕ, bSeq n * x ^ n
private noncomputable def hFun1 (x : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * bSeq (n + 1) * x ^ n
private noncomputable def hFun2 (x : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * ((n : ℝ) + 2) * bSeq (n + 2) * x ^ n

private lemma bSeq_bound0 (n : ℕ) : |bSeq n| ≤ 1 * ((n + 1 : ℕ) : ℝ) ^ 0 := by
  rw [abs_of_pos (bSeq_pos n), pow_zero, mul_one]; exact bSeq_le_one n

private lemma bSeq_bound1 (n : ℕ) : |((n : ℝ) + 1) * bSeq (n + 1)| ≤ 1 * ((n + 1 : ℕ) : ℝ) ^ 1 := by
  rw [abs_of_pos (mul_pos (by positivity) (bSeq_pos _)), pow_one, one_mul]
  push_cast
  have h := mul_le_mul_of_nonneg_left (bSeq_le_one (n + 1)) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
  linarith

private lemma bSeq_bound2 (n : ℕ) :
    |((n : ℝ) + 1) * ((n : ℝ) + 2) * bSeq (n + 2)| ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
  rw [abs_of_pos (mul_pos (mul_pos (by positivity) (by positivity)) (bSeq_pos _))]
  have h1 : ((n : ℝ) + 1) * ((n : ℝ) + 2) * bSeq (n + 2) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) * 1 :=
    mul_le_mul_of_nonneg_left (bSeq_le_one (n + 2)) (by positivity)
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma hasDerivAt_hFun {x : ℝ} (hx : |x| < 1) : HasDerivAt hFun (hFun1 x) x :=
  hasDerivAt_unit_pseries 1 0 (by norm_num) bSeq_bound0 hx

private lemma hasDerivAt_hFun1 {x : ℝ} (hx : |x| < 1) : HasDerivAt hFun1 (hFun2 x) x := by
  have h := hasDerivAt_unit_pseries 1 1 (by norm_num) bSeq_bound1 hx
  refine h.congr_deriv ?_
  unfold hFun2
  refine tsum_congr fun n => by push_cast; ring

private lemma hFun_zero : hFun 0 = 1 := by
  unfold hFun
  rw [tsum_eq_single 0]
  · simp [bSeq]
  · intro n hn; rw [zero_pow hn, mul_zero]

private lemma hFun_ode {x : ℝ} (hx : |x| < 1) :
    x * (1 - x) * hFun2 x + (3 / 2 - 2 * x) * hFun1 x - 2 / 9 * hFun x = 0 := by
  have hs0 : Summable (fun n : ℕ => bSeq n * x ^ n) :=
    summable_unit_pseries 1 0 (by norm_num) bSeq_bound0 hx
  have hs1 : Summable (fun n : ℕ => ((n : ℝ) + 1) * bSeq (n + 1) * x ^ n) :=
    summable_unit_pseries 1 1 (by norm_num) bSeq_bound1 hx
  have hs2 : Summable (fun n : ℕ => ((n : ℝ) + 1) * ((n : ℝ) + 2) * bSeq (n + 2) * x ^ n) :=
    summable_unit_pseries 2 2 (by norm_num) bSeq_bound2 hx
  have hsum_A : Summable (fun n : ℕ => (n : ℝ) * ((n : ℝ) + 1) * bSeq (n + 1) * x ^ n) := by
    refine summable_unit_pseries 1 2 (by norm_num) (fun n => ?_) hx
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (bSeq_pos _).le)]
    have h1 : (n : ℝ) * ((n : ℝ) + 1) * bSeq (n + 1) ≤ (n : ℝ) * ((n : ℝ) + 1) * 1 :=
      mul_le_mul_of_nonneg_left (bSeq_le_one (n + 1)) (by positivity)
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hsum_B : Summable (fun n : ℕ => (n : ℝ) * bSeq n * x ^ n) := by
    refine summable_unit_pseries 1 1 (by norm_num) (fun n => ?_) hx
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (bSeq_pos _).le)]
    have h1 : (n : ℝ) * bSeq n ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left (bSeq_le_one n) (Nat.cast_nonneg _)
    push_cast; linarith
  have hsum_C : Summable (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * bSeq n * x ^ n) := by
    refine summable_unit_pseries 1 2 (by norm_num) (fun n => ?_) hx
    rw [abs_mul, abs_of_pos (bSeq_pos n)]
    have h1 : |(n : ℝ) * ((n : ℝ) - 1)| ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      rcases n with _ | n
      · simp
      · rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]))]
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 := mul_le_mul h1 (bSeq_le_one n) (bSeq_pos n).le (by positivity)
    linarith
  have hxh2 : x * hFun2 x = ∑' n : ℕ, (n : ℝ) * ((n : ℝ) + 1) * bSeq (n + 1) * x ^ n := by
    rw [hsum_A.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    unfold hFun2
    rw [← tsum_mul_left]
    refine tsum_congr fun n => by rw [pow_succ]; push_cast; ring
  have hxh1 : x * hFun1 x = ∑' n : ℕ, (n : ℝ) * bSeq n * x ^ n := by
    rw [hsum_B.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    unfold hFun1
    rw [← tsum_mul_left]
    refine tsum_congr fun n => by rw [pow_succ]; push_cast; ring
  have hx2h2 : x ^ 2 * hFun2 x = ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * bSeq n * x ^ n := by
    rw [hsum_C.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hsum1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) * bSeq (n + 1) * x ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr hsum_C
    rw [hsum1.tsum_eq_zero_add]
    simp only [zero_add, Nat.cast_one, sub_self, mul_zero, zero_mul]
    unfold hFun2
    rw [← tsum_mul_left]
    refine tsum_congr fun n => by rw [pow_succ, pow_succ]; push_cast; ring
  have hlhs : x * hFun2 x + 3 / 2 * hFun1 x =
      ∑' n : ℕ, ((n : ℝ) + 1) * ((n : ℝ) + 3 / 2) * bSeq (n + 1) * x ^ n := by
    rw [hxh2]; unfold hFun1
    rw [← tsum_mul_left, ← hsum_A.tsum_add (hs1.mul_left (3 / 2))]
    refine tsum_congr fun n => by ring
  have hrhs : x ^ 2 * hFun2 x + 2 * x * hFun1 x + 2 / 9 * hFun x =
      ∑' n : ℕ, ((3 * (n : ℝ) + 1) * (3 * (n : ℝ) + 2) / 9) * bSeq n * x ^ n := by
    rw [hx2h2, show 2 * x * hFun1 x = 2 * (x * hFun1 x) by ring, hxh1]; unfold hFun
    rw [← tsum_mul_left, ← tsum_mul_left,
        ← hsum_C.tsum_add (hsum_B.mul_left 2),
        ← (hsum_C.add (hsum_B.mul_left 2)).tsum_add (hs0.mul_left (2 / 9))]
    refine tsum_congr fun n => by ring
  have heq : x * hFun2 x + 3 / 2 * hFun1 x = x ^ 2 * hFun2 x + 2 * x * hFun1 x + 2 / 9 * hFun x := by
    rw [hlhs, hrhs]
    refine tsum_congr fun n => ?_
    rw [bSeq]
    have hd1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : (n : ℝ) + 3 / 2 ≠ 0 := by positivity
    field_simp [hd1, hd2]
  linarith

private noncomputable def gFun (θ : ℝ) : ℝ := Real.sin θ * hFun (Real.sin θ ^ 2)

private noncomputable def gFun' (θ : ℝ) : ℝ :=
  Real.cos θ * (hFun (Real.sin θ ^ 2) + 2 * Real.sin θ ^ 2 * hFun1 (Real.sin θ ^ 2))

private lemma gFun_eq_three_sin_div_three {θ : ℝ} (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    gFun θ = 3 * Real.sin (θ / 3) := by
  let E : ℝ → ℝ := fun t =>
    (gFun t - 3 * Real.sin (t / 3)) ^ 2 + 9 * (gFun' t - Real.cos (t / 3)) ^ 2
  have hE_deriv : ∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt E 0 t := by
    intro t ht
    have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ht
    have hsin2_lt : |Real.sin t ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hsc := Real.sin_sq_add_cos_sq t
      nlinarith [sq_pos_of_pos hcos]
    have hsin_der := Real.hasDerivAt_sin t
    have hcos_der := Real.hasDerivAt_cos t
    have hx_der : HasDerivAt (fun u => Real.sin u ^ 2) (2 * Real.sin t * Real.cos t) t := by
      have h := (hasDerivAt_pow 2 (Real.sin t)).comp t hsin_der
      exact h.congr_deriv (by ring)
    have hh_comp : HasDerivAt (fun u => hFun (Real.sin u ^ 2))
        (hFun1 (Real.sin t ^ 2) * (2 * Real.sin t * Real.cos t)) t :=
      HasDerivAt.comp t (hasDerivAt_hFun hsin2_lt) hx_der
    have hh1_comp : HasDerivAt (fun u => hFun1 (Real.sin u ^ 2))
        (hFun2 (Real.sin t ^ 2) * (2 * Real.sin t * Real.cos t)) t :=
      HasDerivAt.comp t (hasDerivAt_hFun1 hsin2_lt) hx_der
    have hg_der : HasDerivAt gFun (gFun' t) t := by
      unfold gFun gFun'
      have h := hsin_der.mul hh_comp
      exact h.congr_deriv (by ring)
    have hg'_der : HasDerivAt gFun' (-(1 / 9 : ℝ) * gFun t) t := by
      unfold gFun'
      have hinner : HasDerivAt (fun u => hFun (Real.sin u ^ 2) + 2 * Real.sin u ^ 2 * hFun1 (Real.sin u ^ 2))
          (hFun1 (Real.sin t ^ 2) * (2 * Real.sin t * Real.cos t) +
            ((2 * (2 * Real.sin t * Real.cos t)) * hFun1 (Real.sin t ^ 2) +
              (2 * Real.sin t ^ 2) * (hFun2 (Real.sin t ^ 2) * (2 * Real.sin t * Real.cos t)))) t :=
        hh_comp.add ((hx_der.const_mul 2).mul hh1_comp)
      have h := hcos_der.mul hinner
      refine h.congr_deriv ?_
      have hode := hFun_ode hsin2_lt
      have hsc : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
      unfold gFun
      calc -(Real.sin t) * (hFun (Real.sin t ^ 2) + 2 * Real.sin t ^ 2 * hFun1 (Real.sin t ^ 2)) +
            Real.cos t * (hFun1 (Real.sin t ^ 2) * (2 * Real.sin t * Real.cos t) +
              (2 * (2 * Real.sin t * Real.cos t) * hFun1 (Real.sin t ^ 2) +
                2 * Real.sin t ^ 2 * (hFun2 (Real.sin t ^ 2) * (2 * Real.sin t * Real.cos t))))
          = -(1 / 9 : ℝ) * (Real.sin t * hFun (Real.sin t ^ 2)) +
            4 * Real.sin t * (Real.sin t ^ 2 * (1 - Real.sin t ^ 2) * hFun2 (Real.sin t ^ 2) +
              (3 / 2 - 2 * Real.sin t ^ 2) * hFun1 (Real.sin t ^ 2) - 2 / 9 * hFun (Real.sin t ^ 2)) := by
            have h1 : Real.cos t * (hFun1 (Real.sin t ^ 2) * (2 * Real.sin t * Real.cos t) +
                (2 * (2 * Real.sin t * Real.cos t) * hFun1 (Real.sin t ^ 2) +
                  2 * Real.sin t ^ 2 * (hFun2 (Real.sin t ^ 2) * (2 * Real.sin t * Real.cos t)))) =
                Real.cos t ^ 2 * (6 * Real.sin t * hFun1 (Real.sin t ^ 2) +
                  4 * Real.sin t ^ 3 * hFun2 (Real.sin t ^ 2)) := by ring
            rw [h1, hsc]; ring
        _ = -(1 / 9 : ℝ) * (Real.sin t * hFun (Real.sin t ^ 2)) := by
            rw [hode]; ring
    have hdiv3 : HasDerivAt (fun u : ℝ => u / 3) (1 / 3) t := (hasDerivAt_id t).div_const 3
    have h3sin : HasDerivAt (fun u => 3 * Real.sin (u / 3)) (Real.cos (t / 3)) t := by
      have h := ((Real.hasDerivAt_sin (t / 3)).comp t hdiv3).const_mul 3
      exact h.congr_deriv (by ring)
    have hcos3 : HasDerivAt (fun u => Real.cos (u / 3)) (-(1 / 3 : ℝ) * Real.sin (t / 3)) t := by
      have h := (Real.hasDerivAt_cos (t / 3)).comp t hdiv3
      exact h.congr_deriv (by ring)
    have ht1 : HasDerivAt (fun u => (gFun u - 3 * Real.sin (u / 3)) ^ 2)
        (2 * (gFun t - 3 * Real.sin (t / 3)) * (gFun' t - Real.cos (t / 3))) t := by
      have h := (hasDerivAt_pow 2 (gFun t - 3 * Real.sin (t / 3))).comp t (hg_der.sub h3sin)
      exact h.congr_deriv (by ring)
    have ht2 : HasDerivAt (fun u => 9 * (gFun' u - Real.cos (u / 3)) ^ 2)
        (18 * (gFun' t - Real.cos (t / 3)) * (-(1 / 9 : ℝ) * gFun t + 1 / 3 * Real.sin (t / 3))) t := by
      have h := ((hasDerivAt_pow 2 (gFun' t - Real.cos (t / 3))).comp t (hg'_der.sub hcos3)).const_mul 9
      exact h.congr_deriv (by ring)
    have hE : HasDerivAt E _ t := ht1.add ht2
    exact hE.congr_deriv (by ring)
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hE_eq : E θ = E 0 := const_on_Ioo_of_hasDerivAt_zero hE_deriv hθ h0_mem
  have hE0 : E 0 = 0 := by
    dsimp only [E]; unfold gFun gFun'
    simp [hFun_zero]
  rw [hE0] at hE_eq
  dsimp only [E] at hE_eq
  have hsq : (gFun θ - 3 * Real.sin (θ / 3)) ^ 2 = 0 := by
    nlinarith [sq_nonneg (gFun θ - 3 * Real.sin (θ / 3)), sq_nonneg (gFun' θ - Real.cos (θ / 3))]
  linarith [sq_eq_zero_iff.mp hsq]

private noncomputable def A_tan (θ : ℝ) : ℝ :=
  (3 * Real.sqrt 3 / 2) * Real.log ((Real.sqrt 3 + Real.tan (θ / 3)) / (Real.sqrt 3 - Real.tan (θ / 3)))

private lemma integral_three_sin_third_div_sin :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
      3 * (1 + Real.tan (θ / 3) ^ 2) / (3 - Real.tan (θ / 3) ^ 2) =
      (3 * Real.sqrt 3 / 2) * Real.log 2 := by
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have htan_bounds : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      0 < Real.cos (θ / 3) ∧ 0 ≤ Real.tan (θ / 3) ∧ Real.tan (θ / 3) ≤ 1 / Real.sqrt 3 := by
    intro θ hθ
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hcos : 0 < Real.cos (θ / 3) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    have htan_nn : 0 ≤ Real.tan (θ / 3) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
    have htan_le : Real.tan (θ / 3) ≤ Real.tan (Real.pi / 6) :=
      Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [hθ.2])
    rw [Real.tan_pi_div_six] at htan_le
    exact ⟨hcos, htan_nn, htan_le⟩
  have hder : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt A_tan (3 * (1 + Real.tan (θ / 3) ^ 2) / (3 - Real.tan (θ / 3) ^ 2)) θ := by
    intro θ hθ
    obtain ⟨hcos, htan_nn, htan_le⟩ := htan_bounds θ hθ
    have htan_lt : Real.tan (θ / 3) < Real.sqrt 3 := by
      have : 1 / Real.sqrt 3 < Real.sqrt 3 := by rw [div_lt_iff₀ hrt3_pos]; nlinarith [hsq3]
      linarith
    have hp : 0 < Real.sqrt 3 + Real.tan (θ / 3) := by linarith
    have hm : 0 < Real.sqrt 3 - Real.tan (θ / 3) := by linarith
    have h3m : 3 - Real.tan (θ / 3) ^ 2 ≠ 0 := by
      have : Real.tan (θ / 3) ^ 2 < 3 := by nlinarith [hsq3]
      linarith
    have htan_der : HasDerivAt (fun u => Real.tan (u / 3)) ((1 + Real.tan (θ / 3) ^ 2) / 3) θ := by
      have h := (Real.hasDerivAt_tan hcos.ne').comp θ ((hasDerivAt_id θ).div_const 3)
      refine h.congr_deriv ?_
      rw [Real.tan_eq_sin_div_cos]
      have hsc := Real.sin_sq_add_cos_sq (θ / 3)
      field_simp [hcos.ne']
      linarith
    have hq_der : HasDerivAt (fun u => (Real.sqrt 3 + Real.tan (u / 3)) / (Real.sqrt 3 - Real.tan (u / 3)))
        (2 * Real.sqrt 3 * ((1 + Real.tan (θ / 3) ^ 2) / 3) / (Real.sqrt 3 - Real.tan (θ / 3)) ^ 2) θ := by
      have h1 : HasDerivAt (fun u => Real.sqrt 3 + Real.tan (u / 3)) ((1 + Real.tan (θ / 3) ^ 2) / 3) θ :=
        htan_der.const_add (Real.sqrt 3)
      have h2 : HasDerivAt (fun u => Real.sqrt 3 - Real.tan (u / 3)) (-((1 + Real.tan (θ / 3) ^ 2) / 3)) θ :=
        htan_der.const_sub (Real.sqrt 3)
      have h := h1.div h2 hm.ne'
      exact h.congr_deriv (by ring)
    have hlog_der : HasDerivAt A_tan _ θ :=
      (hq_der.log (div_pos hp hm).ne').const_mul (3 * Real.sqrt 3 / 2)
    refine hlog_der.congr_deriv ?_
    have hden_eq : (Real.sqrt 3 + Real.tan (θ / 3)) * (Real.sqrt 3 - Real.tan (θ / 3)) = 3 - Real.tan (θ / 3) ^ 2 := by
      nlinarith [hsq3]
    field_simp [hp.ne', hm.ne', h3m]
    nlinarith [hsq3]
  have hint : IntervalIntegrable (fun θ => 3 * (1 + Real.tan (θ / 3) ^ 2) / (3 - Real.tan (θ / 3) ^ 2))
      MeasureTheory.volume 0 (Real.pi / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    intro θ hθ
    obtain ⟨hcos, htan_nn, htan_le⟩ := htan_bounds θ hθ
    have htan_cont : ContinuousAt (fun u => Real.tan (u / 3)) θ :=
      ContinuousAt.comp (g := Real.tan) (f := fun u : ℝ => u / 3)
        (Real.continuousAt_tan.mpr hcos.ne') (continuousAt_id.div_const (3 : ℝ))
    have h3m : 3 - Real.tan (θ / 3) ^ 2 ≠ 0 := by
      have htan_lt : Real.tan (θ / 3) < Real.sqrt 3 := by
        have : 1 / Real.sqrt 3 < Real.sqrt 3 := by rw [div_lt_iff₀ hrt3_pos]; nlinarith [hsq3]
        linarith
      nlinarith [hsq3]
    exact (((continuousAt_const.add (htan_cont.pow 2)).const_mul 3).div
      (continuousAt_const.sub (htan_cont.pow 2)) h3m).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  unfold A_tan
  have hA0 : Real.log ((Real.sqrt 3 + Real.tan (0 / 3)) / (Real.sqrt 3 - Real.tan (0 / 3))) = 0 := by
    simp
  have hApi : (Real.sqrt 3 + Real.tan (Real.pi / 2 / 3)) / (Real.sqrt 3 - Real.tan (Real.pi / 2 / 3)) = 2 := by
    rw [show Real.pi / 2 / 3 = Real.pi / 6 by ring, Real.tan_pi_div_six]
    have hden : Real.sqrt 3 - 1 / Real.sqrt 3 ≠ 0 := by
      have : 1 / Real.sqrt 3 < Real.sqrt 3 := by rw [div_lt_iff₀ hrt3_pos]; nlinarith [hsq3]
      linarith
    rw [div_eq_iff hden]
    have hmul : (Real.sqrt 3 + 1 / Real.sqrt 3) * Real.sqrt 3 = (2 * (Real.sqrt 3 - 1 / Real.sqrt 3)) * Real.sqrt 3 := by
      field_simp [hrt3_pos.ne']
      nlinarith [hsq3]
    exact mul_right_cancel₀ hrt3_pos.ne' hmul
  rw [hA0, hApi, mul_zero, sub_zero]

private lemma eval_G_deriv_sum :
    (∑' n : ℕ, 27 / (2 * (n : ℝ) + 1) * U (n : ℝ) 0) = 81 * Real.sqrt 3 * Real.log 2 / Real.pi := by
  let S := Set.Ioc (0 : ℝ) (Real.pi / 2)
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict S
  let f : ℕ → ℝ → ℝ := fun n θ => bSeq n * Real.sin θ ^ (2 * n)
  have hpi_nn : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hf_meas : ∀ n : ℕ, MeasureTheory.AEStronglyMeasurable (f n) μ := fun n =>
    ((Real.continuous_sin.pow (2 * n)).const_mul (bSeq n)).aestronglyMeasurable
  have hf_int : ∀ n : ℕ, MeasureTheory.Integrable (f n) μ := fun n =>
    (((Real.continuous_sin.pow (2 * n)).const_mul (bSeq n)).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hf_nn : ∀ n : ℕ, ∀ θ : ℝ, 0 ≤ f n θ := fun n θ => by
    dsimp only [f]
    have hpow : 0 ≤ Real.sin θ ^ (2 * n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) n
    exact mul_nonneg (bSeq_pos n).le hpow
  have hf_eval : ∀ n : ℕ, ∫ θ, f n θ ∂μ = (Real.pi / 2) * (U (n : ℝ) 0 / (2 * (n : ℝ) + 1)) := by
    intro n
    dsimp only [μ, S, f]
    rw [← intervalIntegral.integral_of_le hpi_nn, intervalIntegral.integral_const_mul,
        integral_sin_pow_even_half_pi n, ← mul_assoc, mul_comm (bSeq n) (Real.pi / 2), mul_assoc, bSeq_mul_wSeq]
  have hlint : ∀ n : ℕ, ∫⁻ θ, ‖f n θ‖ₑ ∂μ = ENNReal.ofReal ((Real.pi / 2) * (U (n : ℝ) 0 / (2 * (n : ℝ) + 1))) := by
    intro n
    rw [← hf_eval n, MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hf_int n) (Filter.Eventually.of_forall (hf_nn n))]
    refine MeasureTheory.lintegral_congr fun θ => ?_
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hf_nn n θ)]
  have hsum_ne_top : (∑' n : ℕ, ∫⁻ θ, ‖f n θ‖ₑ ∂μ) ≠ ⊤ := by
    simp_rw [hlint]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg hpi_nn (div_nonneg (U_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)).le (by positivity)))
      (summable_U_nat_zero_div.mul_left (Real.pi / 2))]
    exact ENNReal.ofReal_ne_top
  have htsum_int := MeasureTheory.integral_tsum hf_meas hsum_ne_top
  simp_rw [hf_eval] at htsum_int
  have hcongr : ∫ θ, (∑' n : ℕ, f n θ) ∂μ =
      ∫ θ, 3 * (1 + Real.tan (θ / 3) ^ 2) / (3 - Real.tan (θ / 3) ^ 2) ∂μ := by
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
    have hne_pt : ∀ᵐ θ ∂MeasureTheory.volume, θ ≠ Real.pi / 2 := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne_pt] with θ hne hmem
    have hθ_oo : θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    have hg := gFun_eq_three_sin_div_three ⟨by linarith [hθ_oo.1, Real.pi_pos], hθ_oo.2⟩
    unfold gFun hFun at hg
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_oo.1 (by linarith [hθ_oo.2, Real.pi_pos])
    have hpow_eq : (∑' n : ℕ, f n θ) = ∑' n : ℕ, bSeq n * (Real.sin θ ^ 2) ^ n := by
      refine tsum_congr fun n => ?_; dsimp only [f]; rw [pow_mul]
    rw [hpow_eq]
    have h1 : (∑' n : ℕ, bSeq n * (Real.sin θ ^ 2) ^ n) = 3 * Real.sin (θ / 3) / Real.sin θ := by
      rw [eq_div_iff hsin_pos.ne', mul_comm]; exact hg
    rw [h1]
    have hcos3 : 0 < Real.cos (θ / 3) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_oo.1, Real.pi_pos], by linarith [hθ_oo.2, Real.pi_pos]⟩
    have hsin3 : Real.sin θ = Real.sin (θ / 3) * (3 - 4 * Real.sin (θ / 3) ^ 2) := by
      have h := Real.sin_three_mul (θ / 3)
      rw [show 3 * (θ / 3) = θ by ring] at h
      linarith
    have hsin3_pos : 0 < Real.sin (θ / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ_oo.1]) (by linarith [hθ_oo.2, Real.pi_pos])
    have h34_pos : 0 < 3 - 4 * Real.sin (θ / 3) ^ 2 := by
      by_contra hle; push Not at hle
      have : Real.sin θ ≤ 0 := by rw [hsin3]; exact mul_nonpos_of_nonneg_of_nonpos hsin3_pos.le hle
      linarith
    have htan_eq : 3 - Real.tan (θ / 3) ^ 2 = (3 - 4 * Real.sin (θ / 3) ^ 2) / Real.cos (θ / 3) ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow]
      have hsc := Real.sin_sq_add_cos_sq (θ / 3)
      field_simp [hcos3.ne']
      linarith
    have h1tan : 1 + Real.tan (θ / 3) ^ 2 = 1 / Real.cos (θ / 3) ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow]
      have hsc := Real.sin_sq_add_cos_sq (θ / 3)
      field_simp [hcos3.ne']
      linarith
    rw [hsin3, htan_eq, h1tan]
    field_simp [hsin3_pos.ne', h34_pos.ne', hcos3.ne']
  have hval : (Real.pi / 2) * (∑' n : ℕ, U (n : ℝ) 0 / (2 * (n : ℝ) + 1)) =
      (3 * Real.sqrt 3 / 2) * Real.log 2 := by
    rw [← tsum_mul_left, ← htsum_int, hcongr]
    dsimp only [μ, S]
    rw [← intervalIntegral.integral_of_le hpi_nn, integral_three_sin_third_div_sin]
  have hsum_eq : (∑' n : ℕ, 27 / (2 * (n : ℝ) + 1) * U (n : ℝ) 0) =
      27 * (∑' n : ℕ, U (n : ℝ) 0 / (2 * (n : ℝ) + 1)) := by
    rw [← tsum_mul_left]; refine tsum_congr fun n => by ring
  rw [hsum_eq]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [eq_div_iff hpi_ne]
  linarith

/-! ### Section 5: Uniform Gamma bounds, parameter differentiation, and Identities (1), (2), (3) -/

private lemma Gamma_bounds_Icc_one_three {t : ℝ} (ht1 : 1 ≤ t) (ht3 : t ≤ 3) :
    (1 / 2 : ℝ) ≤ Real.Gamma t ∧ Real.Gamma t ≤ 2 := by
  have hG1 : Real.Gamma 1 = 1 := Real.Gamma_one
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one, mul_one]
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG2, mul_one]
  have hGt : 0 < Real.Gamma t := Real.Gamma_pos_of_pos (by linarith)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hup : Real.Gamma t ≤ 2 := by
    have hconv := Real.convexOn_log_Gamma.2 (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 3))
      (by linarith : 0 ≤ (3 - t) / 2) (by linarith : 0 ≤ (t - 1) / 2) (by ring)
    simp only [Function.comp_apply, smul_eq_mul] at hconv
    rw [show (3 - t) / 2 * 1 + (t - 1) / 2 * 3 = t by ring, hG1, hG3, Real.log_one, mul_zero, zero_add] at hconv
    have hlog_le : Real.log (Real.Gamma t) ≤ Real.log 2 := by nlinarith
    exact (Real.log_le_log_iff hGt (by norm_num)).mp hlog_le
  have hlo_12 : ∀ s : ℝ, 1 ≤ s → s ≤ 2 → (1 / 2 : ℝ) ≤ Real.Gamma s := by
    intro s hs1 hs2
    have hGs : 0 < Real.Gamma s := Real.Gamma_pos_of_pos (by linarith)
    have h3s : 0 < 3 - s := by linarith
    have ha0 : (0 : ℝ) ≤ 1 / (3 - s) := div_nonneg (by norm_num) h3s.le
    have hb0 : (0 : ℝ) ≤ (2 - s) / (3 - s) := div_nonneg (by linarith) h3s.le
    have hab : 1 / (3 - s) + (2 - s) / (3 - s) = 1 := by field_simp [h3s.ne']; ring
    have hconv := Real.convexOn_log_Gamma.2 (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < s))
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 3)) ha0 hb0 hab
    simp only [Function.comp_apply, smul_eq_mul] at hconv
    have hcomb : 1 / (3 - s) * s + (2 - s) / (3 - s) * 3 = 2 := by field_simp [h3s.ne']; ring
    rw [hcomb, hG2, hG3, Real.log_one] at hconv
    have hmul : 0 ≤ Real.log (Real.Gamma s) + (2 - s) * Real.log 2 := by
      have h := mul_le_mul_of_nonneg_left hconv h3s.le
      have hsimp : (3 - s) * (1 / (3 - s) * Real.log (Real.Gamma s) + (2 - s) / (3 - s) * Real.log 2) =
          Real.log (Real.Gamma s) + (2 - s) * Real.log 2 := by field_simp [h3s.ne']
      linarith
    have hlog_ge : Real.log (1 / 2 : ℝ) ≤ Real.log (Real.Gamma s) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      nlinarith
    exact (Real.log_le_log_iff (by norm_num) hGs).mp hlog_ge
  refine ⟨?_, hup⟩
  by_cases h2 : t ≤ 2
  · exact hlo_12 t ht1 h2
  · push Not at h2
    have h1 := hlo_12 (t - 1) (by linarith) (by linarith)
    have hstep : Real.Gamma t = (t - 1) * Real.Gamma (t - 1) := by
      conv_lhs => rw [show t = (t - 1) + 1 by ring]
      exact Real.Gamma_add_one (by linarith)
    rw [hstep]
    nlinarith

private lemma Gamma_bounds_Icc_half_six {t : ℝ} (ht1 : (1 / 3 : ℝ) ≤ t) (ht6 : t ≤ 6) :
    (1 / 8 : ℝ) ≤ Real.Gamma t ∧ Real.Gamma t ≤ 120 := by
  by_cases h1 : t < 1
  · obtain ⟨hlo, hup⟩ := Gamma_bounds_Icc_one_three (by linarith : 1 ≤ t + 1) (by linarith : t + 1 ≤ 3)
    have hstep := Real.Gamma_add_one (by linarith : t ≠ 0)
    constructor <;> nlinarith
  · push Not at h1
    by_cases h3 : t ≤ 3
    · obtain ⟨hlo, hup⟩ := Gamma_bounds_Icc_one_three h1 h3
      constructor <;> linarith
    · push Not at h3
      by_cases h4 : t ≤ 4
      · obtain ⟨hlo, hup⟩ := Gamma_bounds_Icc_one_three (by linarith : 1 ≤ t - 1) (by linarith : t - 1 ≤ 3)
        have hstep : Real.Gamma t = (t - 1) * Real.Gamma (t - 1) := by
          conv_lhs => rw [show t = (t - 1) + 1 by ring]
          exact Real.Gamma_add_one (by linarith)
        rw [hstep]; constructor <;> nlinarith
      · push Not at h4
        by_cases h5 : t ≤ 5
        · obtain ⟨hlo, hup⟩ := Gamma_bounds_Icc_one_three (by linarith : 1 ≤ t - 2) (by linarith : t - 2 ≤ 3)
          have hstep : Real.Gamma t = (t - 1) * (t - 2) * Real.Gamma (t - 2) := by
            have s1 : Real.Gamma t = (t - 1) * Real.Gamma (t - 1) := by
              conv_lhs => rw [show t = (t - 1) + 1 by ring]
              exact Real.Gamma_add_one (by linarith)
            have s2 : Real.Gamma (t - 1) = (t - 2) * Real.Gamma (t - 2) := by
              conv_lhs => rw [show t - 1 = (t - 2) + 1 by ring]
              exact Real.Gamma_add_one (by linarith)
            rw [s1, s2]; ring
          rw [hstep]
          have hp_lo : (6 : ℝ) ≤ (t - 1) * (t - 2) := by nlinarith
          have hp_hi : (t - 1) * (t - 2) ≤ 12 := by nlinarith
          constructor <;> nlinarith
        · push Not at h5
          obtain ⟨hlo, hup⟩ := Gamma_bounds_Icc_one_three (by linarith : 1 ≤ t - 3) (by linarith : t - 3 ≤ 3)
          have hstep : Real.Gamma t = (t - 1) * (t - 2) * (t - 3) * Real.Gamma (t - 3) := by
            have s1 : Real.Gamma t = (t - 1) * Real.Gamma (t - 1) := by
              conv_lhs => rw [show t = (t - 1) + 1 by ring]
              exact Real.Gamma_add_one (by linarith)
            have s2 : Real.Gamma (t - 1) = (t - 2) * Real.Gamma (t - 2) := by
              conv_lhs => rw [show t - 1 = (t - 2) + 1 by ring]
              exact Real.Gamma_add_one (by linarith)
            have s3 : Real.Gamma (t - 2) = (t - 3) * Real.Gamma (t - 3) := by
              conv_lhs => rw [show t - 2 = (t - 3) + 1 by ring]
              exact Real.Gamma_add_one (by linarith)
            rw [s1, s2, s3]; ring
          rw [hstep]
          have h12_lo : (12 : ℝ) ≤ (t - 1) * (t - 2) := by nlinarith
          have h12_hi : (t - 1) * (t - 2) ≤ 20 := by nlinarith
          have h123_lo : (24 : ℝ) ≤ (t - 1) * (t - 2) * (t - 3) := by nlinarith
          have h123_hi : (t - 1) * (t - 2) * (t - 3) ≤ 60 := by nlinarith
          constructor <;> nlinarith

private lemma abs_gammaLogDeriv_le {x : ℝ} (hx : (1 / 2 : ℝ) ≤ x) :
    |gammaLogDeriv x| ≤ x + 7 := by
  by_cases h2 : 2 ≤ x
  · obtain ⟨hlo, hup⟩ := log_sub_one_le_gammaLogDeriv_le_log (by linarith : 1 < x)
    have hnn : 0 ≤ gammaLogDeriv x := le_trans (Real.log_nonneg (by linarith)) hlo
    have hle : gammaLogDeriv x ≤ x - 1 := le_trans hup (Real.log_le_sub_one_of_pos (by linarith))
    rw [abs_of_nonneg hnn]; linarith
  · push Not at h2
    obtain ⟨hlo, hup⟩ := log_sub_one_le_gammaLogDeriv_le_log (by linarith : 1 < x + 2)
    have hnn2 : 0 ≤ gammaLogDeriv (x + 2) := le_trans (Real.log_nonneg (by linarith)) hlo
    have hle2 : gammaLogDeriv (x + 2) ≤ x + 1 :=
      le_trans hup (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x + 2)])
    have hstep1 := gammaLogDeriv_add_one (by linarith : 0 < x)
    have hstep2 := gammaLogDeriv_add_one (by linarith : 0 < x + 1)
    rw [show x + 1 + 1 = x + 2 by ring] at hstep2
    have h1x : 1 / x ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h1x1 : 1 / (x + 1) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h1x_nn : 0 ≤ 1 / x := by positivity
    have h1x1_nn : 0 ≤ 1 / (x + 1) := by positivity
    rw [abs_le]
    constructor <;> linarith

private lemma half_mul_Gamma_mul_rpow_le_Gamma_add {t s : ℝ} (ht : 1 ≤ t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 / 2 : ℝ) * Real.Gamma t * t ^ s ≤ Real.Gamma (t + s) := by
  have ht0 : 0 < t := by linarith
  have hts0 : 0 < t + s := by linarith
  have hlow := mul_div_rpow_le_Gamma_add ht0 hs0 hs1
  have hts_le : t + s ≤ 2 * t := by linarith
  have hpow1 : (t + s) ^ (1 - s) ≤ (2 * t) ^ (1 - s) :=
    Real.rpow_le_rpow hts0.le hts_le (by linarith)
  have hpow2 : (2 : ℝ) ^ (1 - s) ≤ 2 := by
    calc (2 : ℝ) ^ (1 - s) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have hpow3 : (t + s) ^ (1 - s) ≤ 2 * t ^ (1 - s) := by
    calc (t + s) ^ (1 - s) ≤ (2 * t) ^ (1 - s) := hpow1
      _ = (2 : ℝ) ^ (1 - s) * t ^ (1 - s) := Real.mul_rpow (by norm_num) ht0.le
      _ ≤ 2 * t ^ (1 - s) := mul_le_mul_of_nonneg_right hpow2 (Real.rpow_nonneg ht0.le _)
  have hGt : 0 < Real.Gamma t := Real.Gamma_pos_of_pos ht0
  have hdiv : Real.Gamma t * t / (2 * t ^ (1 - s)) ≤ Real.Gamma t * t / (t + s) ^ (1 - s) :=
    div_le_div_of_nonneg_left (mul_nonneg hGt.le ht0.le) (Real.rpow_pos_of_pos hts0 _) hpow3
  have hsimp : Real.Gamma t * t / (2 * t ^ (1 - s)) = (1 / 2 : ℝ) * Real.Gamma t * t ^ s := by
    have hpow_add : t ^ (1 - s) * t ^ s = t := by rw [← Real.rpow_add ht0]; simp
    have hne : t ^ (1 - s) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
    rw [div_eq_iff (mul_ne_zero (by norm_num) hne)]
    calc Real.Gamma t * t = Real.Gamma t * (t ^ (1 - s) * t ^ s) := by rw [hpow_add]
      _ = (1 / 2 : ℝ) * Real.Gamma t * t ^ s * (2 * t ^ (1 - s)) := by ring
  linarith

private lemma U_nat_b_le {n : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 10) :
    U (n : ℝ) b ≤ 128 * U (n : ℝ) 0 := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1n : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have h2n : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith
  have h4b : Real.Gamma (2 * (n : ℝ) + 1 + 4 * b) ≤ 2 * Real.Gamma (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ^ (4 * b) := by
    have h1 := Gamma_add_le_mul_rpow (x := 2 * (n : ℝ) + 1) (s := 4 * b) (by linarith) (by linarith) (by linarith)
    have h2 : (2 * (n : ℝ) + 1) ^ (4 * b) ≤ (2 * ((n : ℝ) + 1)) ^ (4 * b) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have h3 : (2 : ℝ) ^ (4 * b) ≤ 2 := by
      calc (2 : ℝ) ^ (4 * b) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have h4 : (2 * (n : ℝ) + 1) ^ (4 * b) ≤ 2 * ((n : ℝ) + 1) ^ (4 * b) := by
      calc (2 * (n : ℝ) + 1) ^ (4 * b) ≤ (2 * ((n : ℝ) + 1)) ^ (4 * b) := h2
        _ = (2 : ℝ) ^ (4 * b) * ((n : ℝ) + 1) ^ (4 * b) := Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ 2 * ((n : ℝ) + 1) ^ (4 * b) := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (by linarith) _)
    have hG := Real.Gamma_pos_of_pos (by linarith : 0 < 2 * (n : ℝ) + 1)
    nlinarith [mul_le_mul_of_nonneg_left h4 hG.le]
  have hG3b : Real.Gamma (3 * b + 1) ≤ 2 := (Gamma_bounds_Icc_one_three (by linarith) (by linarith)).2
  have hGb1 : (1 / 2 : ℝ) ≤ Real.Gamma (b + 1) := (Gamma_bounds_Icc_one_three (by linarith) (by linarith)).1
  have hG2b2 : (1 / 2 : ℝ) ≤ Real.Gamma (2 * b + 2) := (Gamma_bounds_Icc_one_three (by linarith) (by linarith)).1
  have h729 : (1 : ℝ) ≤ (729 : ℝ) ^ b := Real.one_le_rpow (by norm_num) hb0
  have hnb : (1 / 2 : ℝ) * Real.Gamma ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ b ≤ Real.Gamma ((n : ℝ) + 1 + b) :=
    half_mul_Gamma_mul_rpow_le_Gamma_add h1n hb0 (by linarith)
  have hn2b : (1 / 2 : ℝ) * Real.Gamma ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (2 * b) ≤ Real.Gamma ((n : ℝ) + 1 + 2 * b) :=
    half_mul_Gamma_mul_rpow_le_Gamma_add h1n (by linarith) (by linarith)
  have h2nb : (1 / 2 : ℝ) * Real.Gamma (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ^ b ≤ Real.Gamma (2 * (n : ℝ) + 1 + b) := by
    have h1 := half_mul_Gamma_mul_rpow_le_Gamma_add h2n hb0 (by linarith)
    have h2 : ((n : ℝ) + 1) ^ b ≤ (2 * (n : ℝ) + 1) ^ b :=
      Real.rpow_le_rpow (by linarith) (by linarith) hb0
    have hG := Real.Gamma_pos_of_pos (by linarith : 0 < 2 * (n : ℝ) + 1)
    exact le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) h1
  have hpow4 : ((n : ℝ) + 1) ^ b * ((n : ℝ) + 1) ^ b * ((n : ℝ) + 1) ^ (2 * b) = ((n : ℝ) + 1) ^ (4 * b) := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; ring_nf
  unfold U
  simp only [mul_zero, zero_add, Real.Gamma_one, Real.rpow_zero, mul_one]
  rw [show Real.Gamma (2 : ℝ) = 1 by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one, mul_one], mul_one]
  rw [show 4 * b + 1 + 2 * (n : ℝ) = 2 * (n : ℝ) + 1 + 4 * b by ring,
      show b + 1 + (n : ℝ) = (n : ℝ) + 1 + b by ring,
      show b + 1 + 2 * (n : ℝ) = 2 * (n : ℝ) + 1 + b by ring,
      show 2 * b + 1 + (n : ℝ) = (n : ℝ) + 1 + 2 * b by ring,
      show 1 + (n : ℝ) = (n : ℝ) + 1 by ring,
      show 1 + 2 * (n : ℝ) = 2 * (n : ℝ) + 1 by ring]
  have hG3n_pos : 0 < Real.Gamma (1 + 3 * (n : ℝ)) := Real.Gamma_pos_of_pos (by linarith)
  have hG2n_pos : 0 < Real.Gamma (2 * (n : ℝ) + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGn_pos : 0 < Real.Gamma ((n : ℝ) + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h27_pos : (0 : ℝ) < (27 : ℝ) ^ (n : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hp4_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ (4 * b) := Real.rpow_pos_of_pos (by linarith) _
  have hnum_le : Real.Gamma (1 + 3 * (n : ℝ)) * Real.Gamma (2 * (n : ℝ) + 1 + 4 * b) * Real.Gamma (3 * b + 1) ≤
      4 * (Real.Gamma (1 + 3 * (n : ℝ)) * Real.Gamma (2 * (n : ℝ) + 1)) * ((n : ℝ) + 1) ^ (4 * b) := by
    have h1 := mul_le_mul h4b hG3b (Real.Gamma_pos_of_pos (by linarith)).le (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 hG3n_pos.le
    linarith
  have hden_ge : (1 / 32 : ℝ) * (Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) * Real.Gamma (2 * (n : ℝ) + 1) *
      Real.Gamma ((n : ℝ) + 1) * (27 : ℝ) ^ (n : ℝ)) * ((n : ℝ) + 1) ^ (4 * b) ≤
      Real.Gamma ((n : ℝ) + 1) * Real.Gamma (b + 1) * Real.Gamma ((n : ℝ) + 1 + b) *
      Real.Gamma (2 * (n : ℝ) + 1 + b) * Real.Gamma ((n : ℝ) + 1 + 2 * b) * Real.Gamma (2 * b + 2) *
      (27 : ℝ) ^ (n : ℝ) * (729 : ℝ) ^ b := by
    have hp1 := mul_le_mul hGb1 hnb (by positivity) (by positivity)
    have hp2 := mul_le_mul hp1 h2nb (by positivity) (by positivity)
    have hp3 := mul_le_mul hp2 hn2b (by positivity) (by positivity)
    have hp4 := mul_le_mul hp3 hG2b2 (by positivity) (by positivity)
    have hp5 := mul_le_mul hp4 h729 (by positivity) (by positivity)
    have hp6 := mul_le_mul_of_nonneg_left hp5 (mul_pos hGn_pos h27_pos).le
    calc (1 / 32 : ℝ) * (Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) * Real.Gamma (2 * (n : ℝ) + 1) *
            Real.Gamma ((n : ℝ) + 1) * (27 : ℝ) ^ (n : ℝ)) * ((n : ℝ) + 1) ^ (4 * b)
        = (1 / 32 : ℝ) * (Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) * Real.Gamma (2 * (n : ℝ) + 1) *
            Real.Gamma ((n : ℝ) + 1) * (27 : ℝ) ^ (n : ℝ)) *
            (((n : ℝ) + 1) ^ b * ((n : ℝ) + 1) ^ b * ((n : ℝ) + 1) ^ (2 * b)) := by rw [hpow4]
      _ = Real.Gamma ((n : ℝ) + 1) * (27 : ℝ) ^ (n : ℝ) *
            (1 / 2 * (1 / 2 * Real.Gamma ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ b) *
              (1 / 2 * Real.Gamma (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ^ b) *
              (1 / 2 * Real.Gamma ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (2 * b)) * (1 / 2) * 1) := by ring
      _ ≤ Real.Gamma ((n : ℝ) + 1) * (27 : ℝ) ^ (n : ℝ) *
            (Real.Gamma (b + 1) * Real.Gamma ((n : ℝ) + 1 + b) * Real.Gamma (2 * (n : ℝ) + 1 + b) *
              Real.Gamma ((n : ℝ) + 1 + 2 * b) * Real.Gamma (2 * b + 2) * (729 : ℝ) ^ b) := hp6
      _ = _ := by ring
  have hden_pos : 0 < (1 / 32 : ℝ) * (Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) *
      Real.Gamma (2 * (n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) * (27 : ℝ) ^ (n : ℝ)) *
      ((n : ℝ) + 1) ^ (4 * b) := by positivity
  calc Real.Gamma (1 + 3 * (n : ℝ)) * Real.Gamma (2 * (n : ℝ) + 1 + 4 * b) * Real.Gamma (3 * b + 1) /
        (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (b + 1) * Real.Gamma ((n : ℝ) + 1 + b) *
          Real.Gamma (2 * (n : ℝ) + 1 + b) * Real.Gamma ((n : ℝ) + 1 + 2 * b) * Real.Gamma (2 * b + 2) *
          (27 : ℝ) ^ (n : ℝ) * (729 : ℝ) ^ b)
      ≤ (4 * (Real.Gamma (1 + 3 * (n : ℝ)) * Real.Gamma (2 * (n : ℝ) + 1)) * ((n : ℝ) + 1) ^ (4 * b)) /
        ((1 / 32 : ℝ) * (Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) * Real.Gamma (2 * (n : ℝ) + 1) *
          Real.Gamma ((n : ℝ) + 1) * (27 : ℝ) ^ (n : ℝ)) * ((n : ℝ) + 1) ^ (4 * b)) :=
        div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
    _ = 128 * (Real.Gamma (1 + 3 * (n : ℝ)) * Real.Gamma (2 * (n : ℝ) + 1) /
        (Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) * Real.Gamma (2 * (n : ℝ) + 1) *
          Real.Gamma ((n : ℝ) + 1) * (27 : ℝ) ^ (n : ℝ))) := by
        field_simp [hp4_pos.ne', hGn_pos.ne', hG2n_pos.ne', h27_pos.ne']
        ring

private lemma hasDerivAt_log_Gamma_linear {α β x : ℝ} (hpos : 0 < α * x + β) :
    HasDerivAt (fun t : ℝ => Real.log (Real.Gamma (α * t + β))) (α * gammaLogDeriv (α * x + β)) x := by
  have hlin : HasDerivAt (fun t : ℝ => α * t + β) α x := by
    have h := ((hasDerivAt_id x).const_mul α).add_const β
    exact h.congr_deriv (by ring)
  have hG := (hasDerivAt_Gamma_pos hpos).log (Real.Gamma_pos_of_pos hpos).ne'
  have h := hG.comp x hlin
  exact h.congr_deriv (by unfold gammaLogDeriv; ring)

private lemma hasDerivAt_of_hasDerivAt_log {f : ℝ → ℝ} {x L : ℝ}
    (hpos : ∀ᶠ t in nhds x, 0 < f t)
    (hlog : HasDerivAt (fun t => Real.log (f t)) L x) :
    HasDerivAt f (f x * L) x := by
  have hexp : HasDerivAt (fun t => Real.exp (Real.log (f t))) (Real.exp (Real.log (f x)) * L) x :=
    hlog.exp
  have hx_pos : 0 < f x := hpos.self_of_nhds
  rw [Real.exp_log hx_pos] at hexp
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [hpos] with t ht
  exact (Real.exp_log ht).symm

private lemma log_U_eq {a x : ℝ} (ha : -(1 / 8 : ℝ) ≤ a) (hx : -(1 / 8 : ℝ) ≤ x) :
    Real.log (U a x) =
      Real.log (Real.Gamma (1 + 3 * a)) + Real.log (Real.Gamma (4 * x + 1 + 2 * a)) +
      Real.log (Real.Gamma (3 * x + 1)) - Real.log (Real.Gamma (1 + a)) -
      Real.log (Real.Gamma (x + 1)) - Real.log (Real.Gamma (x + 1 + a)) -
      Real.log (Real.Gamma (x + 1 + 2 * a)) - Real.log (Real.Gamma (2 * x + 1 + a)) -
      Real.log (Real.Gamma (2 * x + 2)) - a * Real.log 27 - x * Real.log 729 := by
  unfold U
  have h1 : 0 < Real.Gamma (1 + 3 * a) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (4 * x + 1 + 2 * a) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.Gamma (3 * x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < Real.Gamma (1 + a) := Real.Gamma_pos_of_pos (by linarith)
  have h5 : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h6 : 0 < Real.Gamma (x + 1 + a) := Real.Gamma_pos_of_pos (by linarith)
  have h7 : 0 < Real.Gamma (x + 1 + 2 * a) := Real.Gamma_pos_of_pos (by linarith)
  have h8 : 0 < Real.Gamma (2 * x + 1 + a) := Real.Gamma_pos_of_pos (by linarith)
  have h9 : 0 < Real.Gamma (2 * x + 2) := Real.Gamma_pos_of_pos (by linarith)
  have h10 : (0 : ℝ) < (27 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) a
  have h11 : (0 : ℝ) < (729 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
  rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) h3.ne', Real.log_mul h1.ne' h2.ne',
      Real.log_mul (by positivity) h11.ne', Real.log_mul (by positivity) h10.ne',
      Real.log_mul (by positivity) h9.ne', Real.log_mul (by positivity) h8.ne',
      Real.log_mul (by positivity) h7.ne', Real.log_mul (by positivity) h6.ne',
      Real.log_mul h4.ne' h5.ne',
      Real.log_rpow (by norm_num : (0 : ℝ) < 27), Real.log_rpow (by norm_num : (0 : ℝ) < 729)]
  ring

private noncomputable def dlogU_da (a x : ℝ) : ℝ :=
  3 * gammaLogDeriv (1 + 3 * a) + 2 * gammaLogDeriv (4 * x + 1 + 2 * a) -
  gammaLogDeriv (1 + a) - gammaLogDeriv (x + 1 + a) - 2 * gammaLogDeriv (x + 1 + 2 * a) -
  gammaLogDeriv (2 * x + 1 + a) - Real.log 27

private noncomputable def F_da (a x : ℝ) : ℝ :=
  ((60 * x + 26) + (66 * x ^ 2 + (37 + 60 * a) * x + (4 + 26 * a)) * dlogU_da a x) * U a x

private lemma hasDerivAt_F_a {a x : ℝ} (ha : a ∈ Set.Ioo (-(1 / 10 : ℝ)) (1 / 10)) (hx : -(1 / 8 : ℝ) ≤ x) :
    HasDerivAt (fun t => F t x) (F_da a x) a := by
  have hU_der : HasDerivAt (fun t => U t x) (U a x * dlogU_da a x) a := by
    refine hasDerivAt_of_hasDerivAt_log ?_ ?_
    · filter_upwards [isOpen_Ioo.mem_nhds ha] with t ht
      exact U_pos (by linarith [ht.1]) hx
    · have h1 := hasDerivAt_log_Gamma_linear (α := 3) (β := 1) (x := a) (by linarith [ha.1])
      have h2 := hasDerivAt_log_Gamma_linear (α := 2) (β := 4 * x + 1) (x := a) (by linarith [ha.1])
      have h3 := hasDerivAt_const a (Real.log (Real.Gamma (3 * x + 1)))
      have h4 := hasDerivAt_log_Gamma_linear (α := 1) (β := 1) (x := a) (by linarith [ha.1])
      have h5 := hasDerivAt_const a (Real.log (Real.Gamma (x + 1)))
      have h6 := hasDerivAt_log_Gamma_linear (α := 1) (β := x + 1) (x := a) (by linarith [ha.1])
      have h7 := hasDerivAt_log_Gamma_linear (α := 2) (β := x + 1) (x := a) (by linarith [ha.1])
      have h8 := hasDerivAt_log_Gamma_linear (α := 1) (β := 2 * x + 1) (x := a) (by linarith [ha.1])
      have h9 := hasDerivAt_const a (Real.log (Real.Gamma (2 * x + 2)))
      have h10 : HasDerivAt (fun t : ℝ => t * Real.log 27) (Real.log 27) a := by
        simpa using (hasDerivAt_id a).mul_const (Real.log 27)
      have h11 := hasDerivAt_const a (x * Real.log 729)
      have hsum := (((((((((h1.add h2).add h3).sub h4).sub h5).sub h6).sub h7).sub h8).sub h9).sub h10).sub h11
      refine (hsum.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [isOpen_Ioo.mem_nhds ha] with t ht
        rw [log_U_eq (by linarith [ht.1]) hx]
        simp only [Pi.add_apply, Pi.sub_apply]
        rw [show 3 * t + 1 = 1 + 3 * t by ring,
            show 2 * t + (4 * x + 1) = 4 * x + 1 + 2 * t by ring,
            show 1 * t + 1 = 1 + t by ring,
            show 1 * t + (x + 1) = x + 1 + t by ring,
            show 2 * t + (x + 1) = x + 1 + 2 * t by ring,
            show 1 * t + (2 * x + 1) = 2 * x + 1 + t by ring]
      · unfold dlogU_da
        rw [show 3 * a + 1 = 1 + 3 * a by ring,
            show 2 * a + (4 * x + 1) = 4 * x + 1 + 2 * a by ring,
            show 1 * a + 1 = 1 + a by ring,
            show 1 * a + (x + 1) = x + 1 + a by ring,
            show 2 * a + (x + 1) = x + 1 + 2 * a by ring,
            show 1 * a + (2 * x + 1) = 2 * x + 1 + a by ring]
        ring
  have hpoly : HasDerivAt (fun t : ℝ => 66 * x ^ 2 + (37 + 60 * t) * x + (4 + 26 * t)) (60 * x + 26) a := by
    have h1 := ((hasDerivAt_id a).const_mul (60 * x + 26)).add_const (66 * x ^ 2 + 37 * x + 4)
    have heq : (fun t : ℝ => 66 * x ^ 2 + (37 + 60 * t) * x + (4 + 26 * t)) =
        fun t : ℝ => (60 * x + 26) * t + (66 * x ^ 2 + 37 * x + 4) := by ext t; ring
    rw [heq]; exact h1.congr_deriv (by ring)
  have h := hpoly.mul hU_der
  exact h.congr_deriv (by unfold F_da; ring)

private noncomputable def dlogU_dx (x : ℝ) : ℝ :=
  4 * gammaLogDeriv (4 * x + 1) + 3 * gammaLogDeriv (3 * x + 1) -
  3 * gammaLogDeriv (x + 1) - 2 * gammaLogDeriv (2 * x + 1) - 2 * gammaLogDeriv (2 * x + 2) -
  Real.log 729

private noncomputable def F_db (x : ℝ) : ℝ :=
  ((132 * x + 37) + (66 * x ^ 2 + 37 * x + 4) * dlogU_dx x) * U 0 x

private lemma hasDerivAt_F_b {x : ℝ} (hx : -(1 / 10 : ℝ) < x) :
    HasDerivAt (fun t => F 0 t) (F_db x) x := by
  have hU_der : HasDerivAt (fun t => U 0 t) (U 0 x * dlogU_dx x) x := by
    refine hasDerivAt_of_hasDerivAt_log ?_ ?_
    · filter_upwards [Ioi_mem_nhds hx] with t ht
      have ht' : -(1 / 10 : ℝ) < t := Set.mem_Ioi.mp ht
      exact U_pos (by norm_num) (by linarith)
    · have h1 := hasDerivAt_log_Gamma_linear (α := 4) (β := 1) (x := x) (by linarith)
      have h2 := hasDerivAt_log_Gamma_linear (α := 3) (β := 1) (x := x) (by linarith)
      have h3 := (hasDerivAt_log_Gamma_linear (α := 1) (β := 1) (x := x) (by linarith)).const_mul 3
      have h4 := hasDerivAt_log_Gamma_linear (α := 2) (β := 1) (x := x) (by linarith)
      have h5 := hasDerivAt_log_Gamma_linear (α := 2) (β := 2) (x := x) (by linarith)
      have h6 : HasDerivAt (fun t : ℝ => t * Real.log 729) (Real.log 729) x := by
        simpa using (hasDerivAt_id x).mul_const (Real.log 729)
      have hsum := ((((h1.add h2).sub h3).sub h4).sub h5).sub h6
      refine (hsum.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioi_mem_nhds hx] with t ht
        have ht' : -(1 / 10 : ℝ) < t := Set.mem_Ioi.mp ht
        rw [log_U_eq (by norm_num) (by linarith)]
        simp only [mul_zero, add_zero, zero_mul, Real.Gamma_one, Real.log_one, Pi.add_apply, Pi.sub_apply]
        rw [show 1 * t + 1 = t + 1 by ring]
        ring
      · unfold dlogU_dx
        rw [show 1 * x + 1 = x + 1 by ring]
        ring
  have hpoly : HasDerivAt (fun t : ℝ => 66 * t ^ 2 + (37 + 60 * 0) * t + (4 + 26 * 0)) (132 * x + 37) x := by
    have h := (((hasDerivAt_pow 2 x).const_mul 66).add ((hasDerivAt_id x).const_mul 37)).add_const 4
    have heq : (fun t : ℝ => 66 * t ^ 2 + (37 + 60 * 0) * t + (4 + 26 * 0)) =
        fun t : ℝ => 66 * t ^ 2 + 37 * t + 4 := by ext t; ring
    rw [heq]; exact h.congr_deriv (by ring)
  have h := hpoly.mul hU_der
  exact h.congr_deriv (by unfold F_db; ring)

private noncomputable def Hbase (x : ℝ) : ℝ :=
  Real.Gamma (3 * x + 1) / (Real.Gamma (x + 1) * Real.Gamma (2 * x + 2)) * (8 / 729 : ℝ) ^ x

private noncomputable def Hterm_dx (x : ℝ) : ℝ :=
  (60 + (60 * x + 26) * (3 * gammaLogDeriv (3 * x + 1) - gammaLogDeriv (x + 1) -
    2 * gammaLogDeriv (2 * x + 2) + Real.log (8 / 729))) * Hbase x

private lemma hasDerivAt_Hterm_x {x : ℝ} (hx : -(1 / 10 : ℝ) < x) :
    HasDerivAt Hterm (Hterm_dx x) x := by
  have hbase_pos : ∀ t : ℝ, -(1 / 10 : ℝ) < t → 0 < Hbase t := fun t ht => by
    unfold Hbase
    have h1 := Real.Gamma_pos_of_pos (by linarith : 0 < 3 * t + 1)
    have h2 := Real.Gamma_pos_of_pos (by linarith : 0 < t + 1)
    have h3 := Real.Gamma_pos_of_pos (by linarith : 0 < 2 * t + 2)
    have h4 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 8 / 729) t
    positivity
  have hbase_der : HasDerivAt Hbase (Hbase x * (3 * gammaLogDeriv (3 * x + 1) -
      gammaLogDeriv (x + 1) - 2 * gammaLogDeriv (2 * x + 2) + Real.log (8 / 729))) x := by
    refine hasDerivAt_of_hasDerivAt_log ?_ ?_
    · filter_upwards [Ioi_mem_nhds hx] with t ht
      exact hbase_pos t ht
    · have h1 := hasDerivAt_log_Gamma_linear (α := 3) (β := 1) (x := x) (by linarith)
      have h2 := hasDerivAt_log_Gamma_linear (α := 1) (β := 1) (x := x) (by linarith)
      have h3 := hasDerivAt_log_Gamma_linear (α := 2) (β := 2) (x := x) (by linarith)
      have h4 : HasDerivAt (fun t : ℝ => t * Real.log (8 / 729)) (Real.log (8 / 729)) x := by
        simpa using (hasDerivAt_id x).mul_const (Real.log (8 / 729))
      have hsum := ((h1.sub h2).sub h3).add h4
      refine (hsum.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioi_mem_nhds hx] with t ht
        have ht' : -(1 / 10 : ℝ) < t := Set.mem_Ioi.mp ht
        unfold Hbase
        have g1 := Real.Gamma_pos_of_pos (by linarith : 0 < 3 * t + 1)
        have g2 := Real.Gamma_pos_of_pos (by linarith : 0 < t + 1)
        have g3 := Real.Gamma_pos_of_pos (by linarith : 0 < 2 * t + 2)
        have g4 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 8 / 729) t
        rw [Real.log_mul (by positivity) g4.ne', Real.log_div g1.ne' (by positivity),
            Real.log_mul g2.ne' g3.ne', Real.log_rpow (by norm_num : (0 : ℝ) < 8 / 729)]
        simp only [Pi.add_apply, Pi.sub_apply]
        rw [show 1 * t + 1 = t + 1 by ring]
        ring
      · rw [show 1 * x + 1 = x + 1 by ring]
        ring
  have hlin : HasDerivAt (fun t : ℝ => 60 * t + 26) 60 x := by
    have h := ((hasDerivAt_id x).const_mul 60).add_const 26
    exact h.congr_deriv (by ring)
  have h : HasDerivAt Hterm (60 * Hbase x + (60 * x + 26) * (Hbase x * (3 * gammaLogDeriv (3 * x + 1) -
      gammaLogDeriv (x + 1) - 2 * gammaLogDeriv (2 * x + 2) + Real.log (8 / 729)))) x := by
    have hm := hlin.mul hbase_der
    exact hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      simp only [Pi.mul_apply]; unfold Hterm Hbase; ring)
  exact h.congr_deriv (by unfold Hterm_dx; ring)

private lemma Hbase_add_nat_le {b : ℝ} (hb : b ∈ Set.Ioo (-(1 / 10 : ℝ)) (1 / 10)) (k : ℕ) :
    Hbase ((k : ℝ) + b) ≤ 10 ^ 6 * (1 / 10 : ℝ) ^ k := by
  have hstep : ∀ x : ℝ, -(1 / 10 : ℝ) ≤ x → Hbase (x + 1) ≤ (1 / 10 : ℝ) * Hbase x := by
    intro x hx
    unfold Hbase
    have hx1 : 0 < x + 1 := by linarith
    have hx2 : 0 < 2 * x + 3 := by linarith
    have hx3 : 0 < 2 * x + 2 := by linarith
    have h3 : Real.Gamma (3 * (x + 1) + 1) = (3 * x + 3) * (3 * x + 2) * (3 * x + 1) * Real.Gamma (3 * x + 1) := by
      rw [show 3 * (x + 1) + 1 = (3 * x + 3) + 1 by ring, Real.Gamma_add_one (by linarith),
          show 3 * x + 3 = (3 * x + 2) + 1 by ring, Real.Gamma_add_one (by linarith),
          show 3 * x + 2 = (3 * x + 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
      ring
    have h1 : Real.Gamma ((x + 1) + 1) = (x + 1) * Real.Gamma (x + 1) := Real.Gamma_add_one (by linarith)
    have h2 : Real.Gamma (2 * (x + 1) + 2) = (2 * x + 3) * (2 * x + 2) * Real.Gamma (2 * x + 2) := by
      rw [show 2 * (x + 1) + 2 = (2 * x + 3) + 1 by ring, Real.Gamma_add_one (by linarith),
          show 2 * x + 3 = (2 * x + 2) + 1 by ring, Real.Gamma_add_one (by linarith)]
      ring
    have hrp : (8 / 729 : ℝ) ^ (x + 1) = (8 / 729 : ℝ) * (8 / 729 : ℝ) ^ x := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    rw [h3, h1, h2, hrp]
    have hratio : (3 * x + 3) * (3 * x + 2) * (3 * x + 1) * (8 / 729 : ℝ) /
        ((x + 1) * ((2 * x + 3) * (2 * x + 2))) ≤ 1 / 10 := by
      rw [div_le_iff₀ (by positivity)]
      have hfac : (3 * x + 3) * (3 * x + 2) * (3 * x + 1) * (8 / 729 : ℝ) -
          (1 / 10 : ℝ) * ((x + 1) * ((2 * x + 3) * (2 * x + 2))) =
          (x + 1) * ((24 / 729 : ℝ) * (3 * x + 2) * (3 * x + 1) - (1 / 5 : ℝ) * (x + 1) * (2 * x + 3)) := by ring
      have hneg : (24 / 729 : ℝ) * (3 * x + 2) * (3 * x + 1) - (1 / 5 : ℝ) * (x + 1) * (2 * x + 3) ≤ 0 := by
        nlinarith [sq_nonneg x]
      have hmul := mul_nonpos_of_nonneg_of_nonpos hx1.le hneg
      linarith
    have g1 := Real.Gamma_pos_of_pos (by linarith : 0 < 3 * x + 1)
    have g2 := Real.Gamma_pos_of_pos (by linarith : 0 < x + 1)
    have g3 := Real.Gamma_pos_of_pos (by linarith : 0 < 2 * x + 2)
    have g4 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 8 / 729) x
    have hg_pos : 0 < Real.Gamma (3 * x + 1) / (Real.Gamma (x + 1) * Real.Gamma (2 * x + 2)) * (8 / 729 : ℝ) ^ x := by
      positivity
    have hsplit : (3 * x + 3) * (3 * x + 2) * (3 * x + 1) * Real.Gamma (3 * x + 1) /
        ((x + 1) * Real.Gamma (x + 1) * ((2 * x + 3) * (2 * x + 2) * Real.Gamma (2 * x + 2))) *
        ((8 / 729 : ℝ) * (8 / 729 : ℝ) ^ x) =
        ((3 * x + 3) * (3 * x + 2) * (3 * x + 1) * (8 / 729 : ℝ) / ((x + 1) * ((2 * x + 3) * (2 * x + 2)))) *
        (Real.Gamma (3 * x + 1) / (Real.Gamma (x + 1) * Real.Gamma (2 * x + 2)) * (8 / 729 : ℝ) ^ x) := by
      field_simp [hx1.ne', hx2.ne', hx3.ne', g2.ne', g3.ne']
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hratio hg_pos.le
  have hbase0 : Hbase b ≤ 10 ^ 6 := by
    unfold Hbase
    have g1 := (Gamma_bounds_Icc_half_six (t := 3 * b + 1) (by linarith [hb.1]) (by linarith [hb.2])).2
    have g2 := (Gamma_bounds_Icc_half_six (t := b + 1) (by linarith [hb.1]) (by linarith [hb.2])).1
    have g3 := (Gamma_bounds_Icc_half_six (t := 2 * b + 2) (by linarith [hb.1]) (by linarith [hb.2])).1
    have hrp : (8 / 729 : ℝ) ^ b ≤ 100 := by
      calc (8 / 729 : ℝ) ^ b ≤ (8 / 729 : ℝ) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith [hb.1])
        _ = 729 / 8 := by rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
        _ ≤ 100 := by norm_num
    have hdiv : Real.Gamma (3 * b + 1) / (Real.Gamma (b + 1) * Real.Gamma (2 * b + 2)) ≤ 120 / ((1 / 8) * (1 / 8)) :=
      div_le_div₀ (by norm_num) g1 (by norm_num) (mul_le_mul g2 g3 (by norm_num) (by linarith))
    have hmul := mul_le_mul hdiv hrp (Real.rpow_nonneg (by norm_num) b) (by norm_num)
    linarith
  induction k with
  | zero => simpa using hbase0
  | succ k ih =>
    push_cast
    rw [show (k : ℝ) + 1 + b = ((k : ℝ) + b) + 1 by ring]
    have h1 := hstep ((k : ℝ) + b) (by linarith [Nat.cast_nonneg (α := ℝ) k, hb.1])
    calc Hbase ((k : ℝ) + b + 1)
        ≤ (1 / 10 : ℝ) * Hbase ((k : ℝ) + b) := h1
      _ ≤ (1 / 10 : ℝ) * (10 ^ 6 * (1 / 10 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = 10 ^ 6 * (1 / 10 : ℝ) ^ (k + 1) := by rw [pow_succ']; ring

private lemma U_box_bound {a x : ℝ} (ha : a ∈ Set.Icc (-(1 / 10 : ℝ)) (1 / 10))
    (hx : x ∈ Set.Icc (-(1 / 10 : ℝ)) (11 / 10)) :
    U a x ≤ 10 ^ 16 := by
  unfold U
  have h1 := (Gamma_bounds_Icc_half_six (t := 1 + 3 * a) (by linarith [ha.1]) (by linarith [ha.2])).2
  have h2 := (Gamma_bounds_Icc_half_six (t := 4 * x + 1 + 2 * a) (by linarith [ha.1, hx.1]) (by linarith [ha.2, hx.2])).2
  have h3 := (Gamma_bounds_Icc_half_six (t := 3 * x + 1) (by linarith [hx.1]) (by linarith [hx.2])).2
  have h4 := (Gamma_bounds_Icc_half_six (t := 1 + a) (by linarith [ha.1]) (by linarith [ha.2])).1
  have h5 := (Gamma_bounds_Icc_half_six (t := x + 1) (by linarith [hx.1]) (by linarith [hx.2])).1
  have h6 := (Gamma_bounds_Icc_half_six (t := x + 1 + a) (by linarith [ha.1, hx.1]) (by linarith [ha.2, hx.2])).1
  have h7 := (Gamma_bounds_Icc_half_six (t := x + 1 + 2 * a) (by linarith [ha.1, hx.1]) (by linarith [ha.2, hx.2])).1
  have h8 := (Gamma_bounds_Icc_half_six (t := 2 * x + 1 + a) (by linarith [ha.1, hx.1]) (by linarith [ha.2, hx.2])).1
  have h9 := (Gamma_bounds_Icc_half_six (t := 2 * x + 2) (by linarith [hx.1]) (by linarith [hx.2])).1
  have h27 : (1 / 27 : ℝ) ≤ (27 : ℝ) ^ a := by
    calc (1 / 27 : ℝ) = (27 : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
      _ ≤ (27 : ℝ) ^ a := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [ha.1])
  have h729 : (1 / 729 : ℝ) ≤ (729 : ℝ) ^ x := by
    calc (1 / 729 : ℝ) = (729 : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
      _ ≤ (729 : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hx.1])
  have hnum : Real.Gamma (1 + 3 * a) * Real.Gamma (4 * x + 1 + 2 * a) * Real.Gamma (3 * x + 1) ≤ 120 * 120 * 120 := by
    have ha1 := mul_le_mul h1 h2 (Real.Gamma_pos_of_pos (by linarith [ha.1, hx.1])).le (by norm_num)
    exact mul_le_mul ha1 h3 (Real.Gamma_pos_of_pos (by linarith [hx.1])).le (by norm_num)
  have hden : (1 / 8 : ℝ) ^ 6 * (1 / 27) * (1 / 729) ≤
      Real.Gamma (1 + a) * Real.Gamma (x + 1) * Real.Gamma (x + 1 + a) * Real.Gamma (x + 1 + 2 * a) *
      Real.Gamma (2 * x + 1 + a) * Real.Gamma (2 * x + 2) * (27 : ℝ) ^ a * (729 : ℝ) ^ x := by
    have p1 := mul_le_mul h4 h5 (by norm_num) (by linarith)
    have p2 := mul_le_mul p1 h6 (by norm_num) (by positivity)
    have p3 := mul_le_mul p2 h7 (by norm_num) (by positivity)
    have p4 := mul_le_mul p3 h8 (by norm_num) (by positivity)
    have p5 := mul_le_mul p4 h9 (by norm_num) (by positivity)
    have p6 := mul_le_mul p5 h27 (by norm_num) (by positivity)
    have p7 := mul_le_mul p6 h729 (by norm_num) (by positivity)
    linarith
  have hdiv := div_le_div₀ (by norm_num) hnum (by positivity) hden
  linarith

/-- Identity (1): `∑' k, (66k^2 + 37k + 4) c_k = 27 √3 / (2π)`. -/
private lemma identity1 :
    HasSum (fun k : ℕ => (66 * (k : ℝ) ^ 2 + 37 * (k : ℝ) + 4) * OMA.S_mo_456433.c k)
      (27 * Real.sqrt 3 / (2 * Real.pi)) := by
  have hsum : Summable (fun k : ℕ => F 0 (k : ℝ)) := by
    simpa only [add_zero] using summable_F (a := 0) (b := 0) (by norm_num) (by norm_num)
  have hcongr : (fun k : ℕ => (66 * (k : ℝ) ^ 2 + 37 * (k : ℝ) + 4) * OMA.S_mo_456433.c k) =
      fun k : ℕ => F 0 (k : ℝ) := by
    ext k; unfold F; rw [U_zero_nat]; ring
  rw [hcongr]
  have hval : (∑' k : ℕ, F 0 (k : ℝ)) = 27 * Real.sqrt 3 / (2 * Real.pi) := by
    rw [tsum_F_eq_Hterm (by norm_num), tsum_Hterm_eq_27]; ring
  rw [← hval]
  exact hsum.hasSum

/-- Key derivative identity in `a`: `HasSum (F_da 0) 0`. -/
private lemma hasSum_F_da_zero : HasSum (fun k : ℕ => F_da 0 (k : ℝ)) 0 := by
  set C : ℝ := 10 ^ 21
  have hsum_u : Summable (fun k : ℕ => C * (((k + 1 : ℕ) : ℝ) ^ 3 * (2 / 3 : ℝ) ^ k)) :=
    (summable_poly_mul_geom (r := 2 / 3) (by norm_num) (by norm_num) 3).mul_left C
  have hsum_0 : Summable (fun k : ℕ => F 0 (k : ℝ)) := by
    simpa only [add_zero] using summable_F (a := 0) (b := 0) (by norm_num) (by norm_num)
  have hder : ∀ (k : ℕ), ∀ a ∈ Set.Ioo (-(1 / 10 : ℝ)) (1 / 10),
      HasDerivAt (fun t : ℝ => F t (k : ℝ)) (F_da a (k : ℝ)) a := fun k a ha =>
    hasDerivAt_F_a ha (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hbound : ∀ (k : ℕ), ∀ a ∈ Set.Ioo (-(1 / 10 : ℝ)) (1 / 10),
      ‖F_da a (k : ℝ)‖ ≤ C * (((k + 1 : ℕ) : ℝ) ^ 3 * (2 / 3 : ℝ) ^ k) := by
    intro k a ha
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hUpos := U_pos (a := a) (x := (k : ℝ)) (by linarith [ha.1]) (by linarith : -(1 / 8 : ℝ) ≤ (k : ℝ))
    have hUle : U a (k : ℝ) ≤ (3 / 2 : ℝ) * 10 ^ 16 * (2 / 3 : ℝ) ^ k := by
      have hu := U_add_nat_le (a := a) (b := 0) (by linarith [ha.1]) (by norm_num) k
      simp only [add_zero] at hu
      have hb0 := U_box_bound (a := a) (x := 0) ⟨ha.1.le, ha.2.le⟩ ⟨by norm_num, by norm_num⟩
      have hb1 := U_box_bound (a := a) (x := 1) ⟨ha.1.le, ha.2.le⟩ ⟨by norm_num, by norm_num⟩
      have hmax : max (U a 0) ((3 / 2 : ℝ) * U a 1) ≤ (3 / 2 : ℝ) * 10 ^ 16 :=
        max_le (by linarith) (by linarith)
      exact hu.trans (mul_le_mul_of_nonneg_right hmax (by positivity))
    have hdlog : |dlogU_da a (k : ℝ)| ≤ 120 * ((k + 1 : ℕ) : ℝ) := by
      unfold dlogU_da
      have g1 := abs_gammaLogDeriv_le (by linarith [ha.1] : (1 / 2 : ℝ) ≤ 1 + 3 * a)
      have g2 := abs_gammaLogDeriv_le (by linarith [ha.1] : (1 / 2 : ℝ) ≤ 4 * (k : ℝ) + 1 + 2 * a)
      have g3 := abs_gammaLogDeriv_le (by linarith [ha.1] : (1 / 2 : ℝ) ≤ 1 + a)
      have g4 := abs_gammaLogDeriv_le (by linarith [ha.1] : (1 / 2 : ℝ) ≤ (k : ℝ) + 1 + a)
      have g5 := abs_gammaLogDeriv_le (by linarith [ha.1] : (1 / 2 : ℝ) ≤ (k : ℝ) + 1 + 2 * a)
      have g6 := abs_gammaLogDeriv_le (by linarith [ha.1] : (1 / 2 : ℝ) ≤ 2 * (k : ℝ) + 1 + a)
      have hlog27 : |Real.log 27| ≤ 27 := by
        rw [abs_of_nonneg (Real.log_nonneg (by norm_num))]
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 27)]
      have htri : |3 * gammaLogDeriv (1 + 3 * a) + 2 * gammaLogDeriv (4 * (k : ℝ) + 1 + 2 * a) -
          gammaLogDeriv (1 + a) - gammaLogDeriv ((k : ℝ) + 1 + a) - 2 * gammaLogDeriv ((k : ℝ) + 1 + 2 * a) -
          gammaLogDeriv (2 * (k : ℝ) + 1 + a) - Real.log 27| ≤
          3 * |gammaLogDeriv (1 + 3 * a)| + 2 * |gammaLogDeriv (4 * (k : ℝ) + 1 + 2 * a)| +
          |gammaLogDeriv (1 + a)| + |gammaLogDeriv ((k : ℝ) + 1 + a)| +
          2 * |gammaLogDeriv ((k : ℝ) + 1 + 2 * a)| + |gammaLogDeriv (2 * (k : ℝ) + 1 + a)| + |Real.log 27| := by
        have t1 := abs_sub (3 * gammaLogDeriv (1 + 3 * a) + 2 * gammaLogDeriv (4 * (k : ℝ) + 1 + 2 * a) -
            gammaLogDeriv (1 + a) - gammaLogDeriv ((k : ℝ) + 1 + a) - 2 * gammaLogDeriv ((k : ℝ) + 1 + 2 * a) -
            gammaLogDeriv (2 * (k : ℝ) + 1 + a)) (Real.log 27)
        have t2 := abs_sub (3 * gammaLogDeriv (1 + 3 * a) + 2 * gammaLogDeriv (4 * (k : ℝ) + 1 + 2 * a) -
            gammaLogDeriv (1 + a) - gammaLogDeriv ((k : ℝ) + 1 + a) - 2 * gammaLogDeriv ((k : ℝ) + 1 + 2 * a))
            (gammaLogDeriv (2 * (k : ℝ) + 1 + a))
        have t3 := abs_sub (3 * gammaLogDeriv (1 + 3 * a) + 2 * gammaLogDeriv (4 * (k : ℝ) + 1 + 2 * a) -
            gammaLogDeriv (1 + a) - gammaLogDeriv ((k : ℝ) + 1 + a)) (2 * gammaLogDeriv ((k : ℝ) + 1 + 2 * a))
        have t4 := abs_sub (3 * gammaLogDeriv (1 + 3 * a) + 2 * gammaLogDeriv (4 * (k : ℝ) + 1 + 2 * a) -
            gammaLogDeriv (1 + a)) (gammaLogDeriv ((k : ℝ) + 1 + a))
        have t5 := abs_sub (3 * gammaLogDeriv (1 + 3 * a) + 2 * gammaLogDeriv (4 * (k : ℝ) + 1 + 2 * a))
            (gammaLogDeriv (1 + a))
        have t6 := abs_add_le (3 * gammaLogDeriv (1 + 3 * a)) (2 * gammaLogDeriv (4 * (k : ℝ) + 1 + 2 * a))
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at t3
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at t6
        linarith
      push_cast; linarith [ha.2]
    have hpoly : |(60 * (k : ℝ) + 26) + (66 * (k : ℝ) ^ 2 + (37 + 60 * a) * (k : ℝ) + (4 + 26 * a)) * dlogU_da a (k : ℝ)| ≤
        15000 * ((k + 1 : ℕ) : ℝ) ^ 3 := by
      have hp : |66 * (k : ℝ) ^ 2 + (37 + 60 * a) * (k : ℝ) + (4 + 26 * a)| ≤ 115 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        rw [abs_of_pos (by nlinarith [ha.1])]; push_cast; nlinarith [ha.2]
      have htri := abs_add_le (60 * (k : ℝ) + 26) ((66 * (k : ℝ) ^ 2 + (37 + 60 * a) * (k : ℝ) + (4 + 26 * a)) * dlogU_da a (k : ℝ))
      have habs1 : |60 * (k : ℝ) + 26| = 60 * (k : ℝ) + 26 := abs_of_pos (by linarith)
      rw [habs1, abs_mul] at htri
      have hm := mul_le_mul hp hdlog (abs_nonneg _) (by positivity)
      have hcube : (k : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) ^ 3 := by
        push_cast; nlinarith [sq_nonneg ((k : ℝ) + 1)]
      have hlin : 60 * (k : ℝ) + 26 ≤ 500 * ((k + 1 : ℕ) : ℝ) ^ 3 := by linarith
      calc |(60 * (k : ℝ) + 26) + (66 * (k : ℝ) ^ 2 + (37 + 60 * a) * (k : ℝ) + (4 + 26 * a)) * dlogU_da a (k : ℝ)|
          ≤ (60 * (k : ℝ) + 26) + 115 * ((k + 1 : ℕ) : ℝ) ^ 2 * (120 * ((k + 1 : ℕ) : ℝ)) := by linarith
        _ ≤ 15000 * ((k + 1 : ℕ) : ℝ) ^ 3 := by nlinarith
    unfold F_da
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hUpos]
    have hm := mul_le_mul hpoly hUle hUpos.le (by positivity)
    dsimp only [C]
    calc _ ≤ 15000 * ((k + 1 : ℕ) : ℝ) ^ 3 * (3 / 2 * 10 ^ 16 * (2 / 3 : ℝ) ^ k) := hm
      _ ≤ 10 ^ 21 * (((k + 1 : ℕ) : ℝ) ^ 3 * (2 / 3 : ℝ) ^ k) := by
          have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 3 * (2 / 3 : ℝ) ^ k := by positivity
          nlinarith
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-(1 / 10 : ℝ)) (1 / 10) := ⟨by norm_num, by norm_num⟩
  have hderiv := hasDerivAt_tsum_of_isPreconnected hsum_u isOpen_Ioo isPreconnected_Ioo hder hbound
    h0_mem hsum_0 h0_mem
  have hconst : (fun a : ℝ => ∑' k : ℕ, F a (k : ℝ)) =ᶠ[nhds (0 : ℝ)]
      fun _ : ℝ => Real.sqrt 3 / (2 * Real.pi) * (∑' k : ℕ, Hterm (k : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with a ha
    exact tsum_F_eq_Hterm ha.1.le
  have hzero : HasDerivAt (fun a : ℝ => ∑' k : ℕ, F a (k : ℝ)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hconst
  have htsum_eq : (∑' k : ℕ, F_da 0 (k : ℝ)) = 0 := hderiv.unique hzero
  have hsum_Fda : Summable (fun k : ℕ => F_da 0 (k : ℝ)) :=
    Summable.of_norm_bounded hsum_u (fun k => hbound k 0 h0_mem)
  have hres := hsum_Fda.hasSum
  rwa [htsum_eq] at hres

private lemma F_da_zero_eq (k : ℕ) :
    F_da 0 (k : ℝ) =
      OMA.S_mo_456433.c k *
        ((66 * (k : ℝ) ^ 2 + 37 * (k : ℝ) + 4) *
          (2 * (harmonic (4 * k) : ℝ) - (harmonic (2 * k) : ℝ) - 3 * (harmonic k : ℝ)) +
          60 * (k : ℝ) + 26) -
      (3 * Real.log 3) * ((66 * (k : ℝ) ^ 2 + 37 * (k : ℝ) + 4) * OMA.S_mo_456433.c k) := by
  unfold F_da dlogU_da
  rw [U_zero_nat]
  have hlog27 : Real.log 27 = 3 * Real.log 3 := by
    rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have h4k : gammaLogDeriv (4 * (k : ℝ) + 1 + 2 * 0) = gammaLogDeriv 1 + (harmonic (4 * k) : ℝ) := by
    rw [show 4 * (k : ℝ) + 1 + 2 * 0 = ((4 * k : ℕ) : ℝ) + 1 by push_cast; ring, gammaLogDeriv_nat_add_one]
  have h2k : gammaLogDeriv (2 * (k : ℝ) + 1 + 0) = gammaLogDeriv 1 + (harmonic (2 * k) : ℝ) := by
    rw [show 2 * (k : ℝ) + 1 + 0 = ((2 * k : ℕ) : ℝ) + 1 by push_cast; ring, gammaLogDeriv_nat_add_one]
  have hk1 : gammaLogDeriv ((k : ℝ) + 1 + 0) = gammaLogDeriv 1 + (harmonic k : ℝ) := by
    rw [add_zero, gammaLogDeriv_nat_add_one]
  have hk2 : gammaLogDeriv ((k : ℝ) + 1 + 2 * 0) = gammaLogDeriv 1 + (harmonic k : ℝ) := by
    rw [mul_zero, add_zero, gammaLogDeriv_nat_add_one]
  rw [show 1 + 3 * (0 : ℝ) = 1 by ring, show 1 + (0 : ℝ) = 1 by ring, h4k, h2k, hk1, hk2, hlog27]
  ring

/-- Identity (2): `∑' k, c_k * ((66k^2 + 37k + 4)(2 H_{4k} - H_{2k} - 3 H_k) + 60k + 26) = 81 √3 log 3 / (2π)`. -/
private lemma identity2 :
    HasSum (fun k : ℕ => OMA.S_mo_456433.c k *
        ((66 * (k : ℝ) ^ 2 + 37 * (k : ℝ) + 4) *
          (2 * (harmonic (4 * k) : ℝ) - (harmonic (2 * k) : ℝ) - 3 * (harmonic k : ℝ)) +
          60 * (k : ℝ) + 26))
      (81 * Real.sqrt 3 * Real.log 3 / (2 * Real.pi)) := by
  have h1 := hasSum_F_da_zero.add (identity1.mul_left (3 * Real.log 3))
  have hval : 0 + 3 * Real.log 3 * (27 * Real.sqrt 3 / (2 * Real.pi)) =
      81 * Real.sqrt 3 * Real.log 3 / (2 * Real.pi) := by ring
  rw [hval] at h1
  refine h1.congr_fun fun k => ?_
  rw [F_da_zero_eq k]
  ring

/-- Key right-derivative of `∑' n, G n b`: `(∑' n, G n b) / b → ∑' n, 27 / (2n + 1) * U n 0` as `b → 0+`. -/
private lemma tendsto_tsum_G_div_b :
    Tendsto (fun b : ℝ => (∑' n : ℕ, G (n : ℝ) b) / b) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑' n : ℕ, 27 / (2 * (n : ℝ) + 1) * U (n : ℝ) 0)) := by
  have hdom : Summable (fun n : ℕ => (6000 : ℝ) * (U (n : ℝ) 0 / (2 * (n : ℝ) + 1))) :=
    summable_U_nat_zero_div.mul_left 6000
  have hpt : ∀ n : ℕ, Tendsto (fun b : ℝ => 27 * (2 * b + 1) * (3 * b + 1) / (b + 2 * (n : ℝ) + 1) * U (n : ℝ) b)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (27 / (2 * (n : ℝ) + 1) * U (n : ℝ) 0)) := by
    intro n
    have hU_cont : ContinuousAt (fun b : ℝ => U (n : ℝ) b) 0 := by
      unfold U
      have hcG : ∀ (α β : ℝ), 0 < β → ContinuousAt (fun b : ℝ => Real.Gamma (α * b + β)) 0 := fun α β hβ =>
        ContinuousAt.comp (g := Real.Gamma) (f := fun b : ℝ => α * b + β)
          (hasDerivAt_Gamma_pos (by linarith : 0 < α * 0 + β)).continuousAt
          ((continuousAt_id.const_mul α).add continuousAt_const)
      have h1 : ContinuousAt (fun b : ℝ => Real.Gamma (1 + 3 * (n : ℝ))) 0 := continuousAt_const
      have h2 : ContinuousAt (fun b : ℝ => Real.Gamma (4 * b + 1 + 2 * (n : ℝ))) 0 := by
        simpa only [add_assoc] using hcG 4 (1 + 2 * (n : ℝ)) (by positivity)
      have h3 : ContinuousAt (fun b : ℝ => Real.Gamma (3 * b + 1)) 0 := hcG 3 1 (by norm_num)
      have h4 : ContinuousAt (fun b : ℝ => Real.Gamma (1 + (n : ℝ))) 0 := continuousAt_const
      have h5 : ContinuousAt (fun b : ℝ => Real.Gamma (b + 1)) 0 := by
        simpa only [one_mul] using hcG 1 1 (by norm_num)
      have h6 : ContinuousAt (fun b : ℝ => Real.Gamma (b + 1 + (n : ℝ))) 0 := by
        simpa only [one_mul, add_assoc] using hcG 1 (1 + (n : ℝ)) (by positivity)
      have h7 : ContinuousAt (fun b : ℝ => Real.Gamma (b + 1 + 2 * (n : ℝ))) 0 := by
        simpa only [one_mul, add_assoc] using hcG 1 (1 + 2 * (n : ℝ)) (by positivity)
      have h8 : ContinuousAt (fun b : ℝ => Real.Gamma (2 * b + 1 + (n : ℝ))) 0 := by
        simpa only [add_assoc] using hcG 2 (1 + (n : ℝ)) (by positivity)
      have h9 : ContinuousAt (fun b : ℝ => Real.Gamma (2 * b + 2)) 0 := hcG 2 2 (by norm_num)
      have h10 : ContinuousAt (fun b : ℝ => (27 : ℝ) ^ (n : ℝ)) 0 := continuousAt_const
      have h11 : ContinuousAt (fun b : ℝ => (729 : ℝ) ^ b) 0 :=
        ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl (by norm_num))
      have hden_ne : Real.Gamma (1 + (n : ℝ)) * Real.Gamma (0 + 1) * Real.Gamma (0 + 1 + (n : ℝ)) *
          Real.Gamma (0 + 1 + 2 * (n : ℝ)) * Real.Gamma (2 * 0 + 1 + (n : ℝ)) * Real.Gamma (2 * 0 + 2) *
          (27 : ℝ) ^ (n : ℝ) * (729 : ℝ) ^ (0 : ℝ) ≠ 0 := by
        have g1 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < 1 + (n : ℝ))
        have g2 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 0 + 1)
        have g3 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < 0 + 1 + (n : ℝ))
        have g4 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < 0 + 1 + 2 * (n : ℝ))
        have g5 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < 2 * 0 + 1 + (n : ℝ))
        have g6 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 * 0 + 2)
        have g7 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 27) (n : ℝ)
        have g8 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 729) (0 : ℝ)
        positivity
      exact ((h1.mul h2).mul h3).div (((((((h4.mul h5).mul h6).mul h7).mul h8).mul h9).mul h10).mul h11) hden_ne
    have hrat : ContinuousAt (fun b : ℝ => 27 * (2 * b + 1) * (3 * b + 1) / (b + 2 * (n : ℝ) + 1)) 0 :=
      (((continuousAt_id.const_mul 2).add continuousAt_const).const_mul 27 |>.mul
        ((continuousAt_id.const_mul 3).add continuousAt_const)).div
        ((continuousAt_id.add continuousAt_const).add continuousAt_const) (by positivity)
    have hmul : Tendsto (fun b : ℝ => 27 * (2 * b + 1) * (3 * b + 1) / (b + 2 * (n : ℝ) + 1) * U (n : ℝ) b)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (27 * (2 * 0 + 1) * (3 * 0 + 1) / (0 + 2 * (n : ℝ) + 1) * U (n : ℝ) 0)) :=
      (hrat.mul hU_cont).tendsto.mono_left nhdsWithin_le_nhds
    simp only [mul_zero, zero_add, mul_one] at hmul
    exact hmul
  have hlim := tendsto_tsum_of_dominated_convergence hdom hpt (by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 10)] with b hb n
    have hbpos : 0 < b := hb.1
    have hUpos := U_pos (a := (n : ℝ)) (x := b) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
    have hUb := U_nat_b_le (n := n) hb.1.le hb.2.le
    have hU0 := U_pos (a := (n : ℝ)) (x := 0) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hnum : 27 * (2 * b + 1) * (3 * b + 1) ≤ 45 := by nlinarith [hb.1, hb.2]
    have hden : 2 * (n : ℝ) + 1 ≤ b + 2 * (n : ℝ) + 1 := by linarith [hb.1]
    have hdiv : 27 * (2 * b + 1) * (3 * b + 1) / (b + 2 * (n : ℝ) + 1) ≤ 45 / (2 * (n : ℝ) + 1) :=
      div_le_div₀ (by norm_num) hnum (by positivity) hden
    have hm := mul_le_mul hdiv hUb hUpos.le (by positivity)
    have hrew : 45 / (2 * (n : ℝ) + 1) * (128 * U (n : ℝ) 0) = 5760 * (U (n : ℝ) 0 / (2 * (n : ℝ) + 1)) := by ring
    calc 27 * (2 * b + 1) * (3 * b + 1) / (b + 2 * (n : ℝ) + 1) * U (n : ℝ) b
        ≤ 45 / (2 * (n : ℝ) + 1) * (128 * U (n : ℝ) 0) := hm
      _ = 5760 * (U (n : ℝ) 0 / (2 * (n : ℝ) + 1)) := hrew
      _ ≤ 6000 * (U (n : ℝ) 0 / (2 * (n : ℝ) + 1)) := by
          have : 0 ≤ U (n : ℝ) 0 / (2 * (n : ℝ) + 1) := div_nonneg hU0.le (by positivity)
          linarith)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hb0 : b ≠ 0 := (Set.mem_Ioi.mp hb).ne'
  rw [← tsum_div_const]
  refine tsum_congr fun n => ?_
  unfold G
  field_simp [hb0]

/-- Key derivative identity in `b`: `HasSum (fun k => F_db k) 0`. -/
private lemma hasSum_F_db_zero : HasSum (fun k : ℕ => F_db (k : ℝ)) 0 := by
  -- 1. Differentiate `b ↦ ∑' k, F 0 (k + b)` at `b = 0`
  set CF : ℝ := 10 ^ 21
  have hsum_uF : Summable (fun k : ℕ => CF * (((k + 1 : ℕ) : ℝ) ^ 3 * (2 / 3 : ℝ) ^ k)) :=
    (summable_poly_mul_geom (r := 2 / 3) (by norm_num) (by norm_num) 3).mul_left CF
  have hsum_F0 : Summable (fun k : ℕ => F 0 ((k : ℝ) + 0)) := by
    simpa only [add_zero] using summable_F (a := 0) (b := 0) (by norm_num) (by norm_num)
  have hder_F : ∀ (k : ℕ), ∀ b ∈ Set.Ioo (-(1 / 10 : ℝ)) (1 / 10),
      HasDerivAt (fun t : ℝ => F 0 ((k : ℝ) + t)) (F_db ((k : ℝ) + b)) b := by
    intro k b hb
    have h := (hasDerivAt_F_b (x := (k : ℝ) + b) (by linarith [Nat.cast_nonneg (α := ℝ) k, hb.1])).comp b
      ((hasDerivAt_id b).const_add (k : ℝ))
    exact h.congr_deriv (by ring)
  have hbound_F : ∀ (k : ℕ), ∀ b ∈ Set.Ioo (-(1 / 10 : ℝ)) (1 / 10),
      ‖F_db ((k : ℝ) + b)‖ ≤ CF * (((k + 1 : ℕ) : ℝ) ^ 3 * (2 / 3 : ℝ) ^ k) := by
    intro k b hb
    set x := (k : ℝ) + b
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hx_lo : -(1 / 10 : ℝ) < x := by dsimp only [x]; linarith [hb.1]
    have hUpos := U_pos (a := 0) (x := x) (by norm_num) (by linarith : -(1 / 8 : ℝ) ≤ x)
    have hUle : U 0 x ≤ (3 / 2 : ℝ) * 10 ^ 16 * (2 / 3 : ℝ) ^ k := by
      have hu := U_add_nat_le (a := 0) (b := b) (by norm_num) (by linarith [hb.1]) k
      have hb0 := U_box_bound (a := 0) (x := b) ⟨by norm_num, by norm_num⟩ ⟨hb.1.le, by linarith [hb.2]⟩
      have hb1 := U_box_bound (a := 0) (x := 1 + b) ⟨by norm_num, by norm_num⟩ ⟨by linarith [hb.1], by linarith [hb.2]⟩
      have hmax : max (U 0 b) ((3 / 2 : ℝ) * U 0 (1 + b)) ≤ (3 / 2 : ℝ) * 10 ^ 16 :=
        max_le (by linarith) (by linarith)
      exact hu.trans (mul_le_mul_of_nonneg_right hmax (by positivity))
    have hdlog : |dlogU_dx x| ≤ 150 * ((k + 1 : ℕ) : ℝ) := by
      unfold dlogU_dx
      have g1 := abs_gammaLogDeriv_le (by linarith : (1 / 2 : ℝ) ≤ 4 * x + 1)
      have g2 := abs_gammaLogDeriv_le (by linarith : (1 / 2 : ℝ) ≤ 3 * x + 1)
      have g3 := abs_gammaLogDeriv_le (by linarith : (1 / 2 : ℝ) ≤ x + 1)
      have g4 := abs_gammaLogDeriv_le (by linarith : (1 / 2 : ℝ) ≤ 2 * x + 1)
      have g5 := abs_gammaLogDeriv_le (by linarith : (1 / 2 : ℝ) ≤ 2 * x + 2)
      have hlog729' : |Real.log 729| ≤ 12 := by
        rw [show (729 : ℝ) = (3 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow, abs_of_nonneg (by positivity)]
        have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
        push_cast; linarith
      have htri : |4 * gammaLogDeriv (4 * x + 1) + 3 * gammaLogDeriv (3 * x + 1) -
          3 * gammaLogDeriv (x + 1) - 2 * gammaLogDeriv (2 * x + 1) - 2 * gammaLogDeriv (2 * x + 2) - Real.log 729| ≤
          4 * |gammaLogDeriv (4 * x + 1)| + 3 * |gammaLogDeriv (3 * x + 1)| +
          3 * |gammaLogDeriv (x + 1)| + 2 * |gammaLogDeriv (2 * x + 1)| +
          2 * |gammaLogDeriv (2 * x + 2)| + |Real.log 729| := by
        have t1 := abs_sub (4 * gammaLogDeriv (4 * x + 1) + 3 * gammaLogDeriv (3 * x + 1) -
            3 * gammaLogDeriv (x + 1) - 2 * gammaLogDeriv (2 * x + 1) - 2 * gammaLogDeriv (2 * x + 2)) (Real.log 729)
        have t2 := abs_sub (4 * gammaLogDeriv (4 * x + 1) + 3 * gammaLogDeriv (3 * x + 1) -
            3 * gammaLogDeriv (x + 1) - 2 * gammaLogDeriv (2 * x + 1)) (2 * gammaLogDeriv (2 * x + 2))
        have t3 := abs_sub (4 * gammaLogDeriv (4 * x + 1) + 3 * gammaLogDeriv (3 * x + 1) -
            3 * gammaLogDeriv (x + 1)) (2 * gammaLogDeriv (2 * x + 1))
        have t4 := abs_sub (4 * gammaLogDeriv (4 * x + 1) + 3 * gammaLogDeriv (3 * x + 1)) (3 * gammaLogDeriv (x + 1))
        have t5 := abs_add_le (4 * gammaLogDeriv (4 * x + 1)) (3 * gammaLogDeriv (3 * x + 1))
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at t2 t3
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at t4
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at t5
        linarith
      dsimp only [x] at g1 g2 g3 g4 g5 ⊢
      push_cast; linarith [hb.2]
    have hpoly : |(132 * x + 37) + (66 * x ^ 2 + 37 * x + 4) * dlogU_dx x| ≤ 18000 * ((k + 1 : ℕ) : ℝ) ^ 3 := by
      have hp : |66 * x ^ 2 + 37 * x + 4| ≤ 115 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        rw [abs_of_pos (by dsimp only [x]; nlinarith [hb.1])]; dsimp only [x]; push_cast; nlinarith [hb.1, hb.2]
      have htri := abs_add_le (132 * x + 37) ((66 * x ^ 2 + 37 * x + 4) * dlogU_dx x)
      have habs1 : |132 * x + 37| = 132 * x + 37 := abs_of_pos (by dsimp only [x]; linarith [hb.1])
      rw [habs1, abs_mul] at htri
      have hm := mul_le_mul hp hdlog (abs_nonneg _) (by positivity)
      have hcube : (k : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) ^ 3 := by
        push_cast; nlinarith [sq_nonneg ((k : ℝ) + 1)]
      have hlin : 132 * x + 37 ≤ 500 * ((k + 1 : ℕ) : ℝ) ^ 3 := by dsimp only [x]; linarith [hb.2]
      calc |(132 * x + 37) + (66 * x ^ 2 + 37 * x + 4) * dlogU_dx x|
          ≤ (132 * x + 37) + 115 * ((k + 1 : ℕ) : ℝ) ^ 2 * (150 * ((k + 1 : ℕ) : ℝ)) := by linarith
        _ ≤ 18000 * ((k + 1 : ℕ) : ℝ) ^ 3 := by nlinarith
    unfold F_db
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hUpos]
    have hm := mul_le_mul hpoly hUle hUpos.le (by positivity)
    dsimp only [CF]
    calc _ ≤ 18000 * ((k + 1 : ℕ) : ℝ) ^ 3 * (3 / 2 * 10 ^ 16 * (2 / 3 : ℝ) ^ k) := hm
      _ ≤ 10 ^ 21 * (((k + 1 : ℕ) : ℝ) ^ 3 * (2 / 3 : ℝ) ^ k) := by
          have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 3 * (2 / 3 : ℝ) ^ k := by positivity
          nlinarith
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-(1 / 10 : ℝ)) (1 / 10) := ⟨by norm_num, by norm_num⟩
  have hderiv_F := hasDerivAt_tsum_of_isPreconnected hsum_uF isOpen_Ioo isPreconnected_Ioo hder_F hbound_F
    h0_mem hsum_F0 h0_mem
  simp only [add_zero] at hderiv_F
  -- 2. Differentiate `b ↦ ∑' k, Hterm (k + b)` at `b = 0`
  set CH : ℝ := 10 ^ 11
  have hsum_uH : Summable (fun k : ℕ => CH * (((k + 1 : ℕ) : ℝ) ^ 2 * (1 / 10 : ℝ) ^ k)) :=
    (summable_poly_mul_geom (r := 1 / 10) (by norm_num) (by norm_num) 2).mul_left CH
  have hsum_H0 : Summable (fun k : ℕ => Hterm ((k : ℝ) + 0)) := by
    have hz : |(8 / 729 : ℝ)| < 1 / 10 := by norm_num
    have hs0 := summable_pseries 1 0 (by norm_num) aSeq_bound0 hz
    have hs1 := summable_pseries 1 1 (by norm_num) aSeq_bound1 hz
    refine ((hs1.mul_left 60).add (hs0.mul_left 26)).congr fun k => ?_
    unfold Hterm; rw [add_zero, ← aSeq_eq_Gamma k, Real.rpow_natCast]; ring
  have hder_H : ∀ (k : ℕ), ∀ b ∈ Set.Ioo (-(1 / 10 : ℝ)) (1 / 10),
      HasDerivAt (fun t : ℝ => Hterm ((k : ℝ) + t)) (Hterm_dx ((k : ℝ) + b)) b := by
    intro k b hb
    have h := (hasDerivAt_Hterm_x (x := (k : ℝ) + b) (by linarith [Nat.cast_nonneg (α := ℝ) k, hb.1])).comp b
      ((hasDerivAt_id b).const_add (k : ℝ))
    exact h.congr_deriv (by ring)
  have hbound_H : ∀ (k : ℕ), ∀ b ∈ Set.Ioo (-(1 / 10 : ℝ)) (1 / 10),
      ‖Hterm_dx ((k : ℝ) + b)‖ ≤ CH * (((k + 1 : ℕ) : ℝ) ^ 2 * (1 / 10 : ℝ) ^ k) := by
    intro k b hb
    set x := (k : ℝ) + b
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hbase_pos : 0 < Hbase x := by
      unfold Hbase
      have g1 := Real.Gamma_pos_of_pos (by dsimp only [x]; linarith [hb.1] : 0 < 3 * x + 1)
      have g2 := Real.Gamma_pos_of_pos (by dsimp only [x]; linarith [hb.1] : 0 < x + 1)
      have g3 := Real.Gamma_pos_of_pos (by dsimp only [x]; linarith [hb.1] : 0 < 2 * x + 2)
      have g4 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 8 / 729) x
      positivity
    have hbase_le := Hbase_add_nat_le hb k
    have hdlog : |3 * gammaLogDeriv (3 * x + 1) - gammaLogDeriv (x + 1) -
        2 * gammaLogDeriv (2 * x + 2) + Real.log (8 / 729)| ≤ 100 * ((k + 1 : ℕ) : ℝ) := by
      have g1 := abs_gammaLogDeriv_le (by dsimp only [x]; linarith [hb.1] : (1 / 2 : ℝ) ≤ 3 * x + 1)
      have g2 := abs_gammaLogDeriv_le (by dsimp only [x]; linarith [hb.1] : (1 / 2 : ℝ) ≤ x + 1)
      have g3 := abs_gammaLogDeriv_le (by dsimp only [x]; linarith [hb.1] : (1 / 2 : ℝ) ≤ 2 * x + 2)
      have hlog8 : |Real.log (8 / 729)| ≤ 12 := by
        rw [Real.log_div (by norm_num) (by norm_num), abs_le]
        have h8_lo : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
        have h8_hi : Real.log 8 ≤ 7 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
        have h729_lo : 0 ≤ Real.log 729 := Real.log_nonneg (by norm_num)
        have h729_hi : Real.log 729 ≤ 12 := by
          rw [show (729 : ℝ) = (3 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]
          push_cast; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
        constructor <;> linarith
      have t1 := abs_add_le (3 * gammaLogDeriv (3 * x + 1) - gammaLogDeriv (x + 1) -
          2 * gammaLogDeriv (2 * x + 2)) (Real.log (8 / 729))
      have t2 := abs_sub (3 * gammaLogDeriv (3 * x + 1) - gammaLogDeriv (x + 1)) (2 * gammaLogDeriv (2 * x + 2))
      have t3 := abs_sub (3 * gammaLogDeriv (3 * x + 1)) (gammaLogDeriv (x + 1))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at t2
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at t3
      dsimp only [x] at g1 g2 g3 ⊢
      push_cast; linarith [hb.2]
    have hpoly : |60 + (60 * x + 26) * (3 * gammaLogDeriv (3 * x + 1) - gammaLogDeriv (x + 1) -
        2 * gammaLogDeriv (2 * x + 2) + Real.log (8 / 729))| ≤ 10000 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have hp : |60 * x + 26| ≤ 90 * ((k + 1 : ℕ) : ℝ) := by
        rw [abs_of_pos (by dsimp only [x]; linarith [hb.1])]; dsimp only [x]; push_cast; linarith [hb.2]
      have htri := abs_add_le 60 ((60 * x + 26) * (3 * gammaLogDeriv (3 * x + 1) - gammaLogDeriv (x + 1) -
        2 * gammaLogDeriv (2 * x + 2) + Real.log (8 / 729)))
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 60), abs_mul] at htri
      have hm := mul_le_mul hp hdlog (abs_nonneg _) (by positivity)
      nlinarith
    unfold Hterm_dx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hbase_pos]
    have hm := mul_le_mul hpoly hbase_le hbase_pos.le (by positivity)
    dsimp only [CH]
    calc _ ≤ 10000 * ((k + 1 : ℕ) : ℝ) ^ 2 * (10 ^ 6 * (1 / 10 : ℝ) ^ k) := hm
      _ ≤ 10 ^ 11 * (((k + 1 : ℕ) : ℝ) ^ 2 * (1 / 10 : ℝ) ^ k) := by
          have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (1 / 10 : ℝ) ^ k := by positivity
          nlinarith
  have hderiv_H := hasDerivAt_tsum_of_isPreconnected hsum_uH isOpen_Ioo isPreconnected_Ioo hder_H hbound_H
    h0_mem hsum_H0 h0_mem
  simp only [add_zero] at hderiv_H
  -- 3. Evaluate `∑' k, Hterm_dx k = -162 * log 2`
  have hH_val : (∑' k : ℕ, Hterm_dx (k : ℝ)) = -162 * Real.log 2 := by
    have hz : |(8 / 729 : ℝ)| < 1 / 10 := by norm_num
    have hs0 := summable_pseries 1 0 (by norm_num) aSeq_bound0 hz
    have hs1 := summable_pseries 1 1 (by norm_num) aSeq_bound1 hz
    have hw0 := summable_pseries 16 1 (by norm_num) aSeq_hCoeff_bound0 hz
    have hw1 := summable_pseries 16 2 (by norm_num) aSeq_hCoeff_bound1 hz
    rw [← eval_Hterm_deriv_sum]
    unfold θW W θW0 W0 θY Y
    rw [← tsum_mul_left, ← tsum_mul_left,
        ← hw1.tsum_add hs0, ← (hw1.add hs0).tsum_add (hs1.mul_left (Real.log (8 / 729))),
        ← hw0.tsum_add (hs0.mul_left (Real.log (8 / 729))),
        ← tsum_mul_left, ← tsum_mul_left,
        ← (((hw1.add hs0).add (hs1.mul_left (Real.log (8 / 729)))).mul_left 60).tsum_add
          ((hw0.add (hs0.mul_left (Real.log (8 / 729)))).mul_left 26)]
    refine tsum_congr fun k => ?_
    unfold Hterm_dx Hbase hCoeff
    rw [← aSeq_eq_Gamma k, Real.rpow_natCast]
    have h3k : gammaLogDeriv (3 * (k : ℝ) + 1) = gammaLogDeriv 1 + (harmonic (3 * k) : ℝ) := by
      rw [show 3 * (k : ℝ) + 1 = ((3 * k : ℕ) : ℝ) + 1 by push_cast; ring, gammaLogDeriv_nat_add_one]
    have h2k1 : gammaLogDeriv (2 * (k : ℝ) + 2) = gammaLogDeriv 1 + (harmonic (2 * k + 1) : ℝ) := by
      rw [show 2 * (k : ℝ) + 2 = ((2 * k + 1 : ℕ) : ℝ) + 1 by push_cast; ring, gammaLogDeriv_nat_add_one]
    rw [h3k, h2k1, gammaLogDeriv_nat_add_one]
    ring
  -- 4. Take right-derivative at `b = 0` of `master_wz_identity` at `a = 0`!
  have hslope_F : Tendsto (fun b : ℝ => ((∑' k : ℕ, F 0 ((k : ℝ) + b)) - ∑' k : ℕ, F 0 (k : ℝ)) / b)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑' k : ℕ, F_db (k : ℝ))) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hderiv_F).mono_left
      (nhdsWithin_mono 0 (fun b (hb : 0 < b) => hb.ne'))
    refine h.congr fun b => ?_
    simp [slope_def_field]
  have hslope_H : Tendsto (fun b : ℝ => ((∑' k : ℕ, Hterm ((k : ℝ) + b)) - ∑' k : ℕ, Hterm (k : ℝ)) / b)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑' k : ℕ, Hterm_dx (k : ℝ))) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hderiv_H).mono_left
      (nhdsWithin_mono 0 (fun b (hb : 0 < b) => hb.ne'))
    refine h.congr fun b => ?_
    simp [slope_def_field]
  have hslope_rhs := (hslope_H.const_mul (Real.sqrt 3 / (2 * Real.pi))).add tendsto_tsum_G_div_b
  have hslope_eq : Tendsto (fun b : ℝ => ((∑' k : ℕ, F 0 ((k : ℝ) + b)) - ∑' k : ℕ, F 0 (k : ℝ)) / b)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.sqrt 3 / (2 * Real.pi) * (∑' k : ℕ, Hterm_dx (k : ℝ)) +
        ∑' n : ℕ, 27 / (2 * (n : ℝ) + 1) * U (n : ℝ) 0)) := by
    refine hslope_rhs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hb0 : 0 < b := Set.mem_Ioi.mp hb
    have h1 := master_wz_identity (a := 0) (b := b) (by norm_num) (by linarith)
    have h0 := tsum_F_eq_Hterm (a := 0) (by norm_num)
    simp only [zero_add] at h1
    rw [h1, h0]
    ring
  have htsum_eq : (∑' k : ℕ, F_db (k : ℝ)) = 0 := by
    have h := tendsto_nhds_unique hslope_F hslope_eq
    rw [hH_val, eval_G_deriv_sum] at h
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    rw [h]; field_simp [hpi]; ring
  have hsum_Fdb : Summable (fun k : ℕ => F_db (k : ℝ)) :=
    Summable.of_norm_bounded hsum_uF (fun k => by simpa only [add_zero] using hbound_F k 0 h0_mem)
  have hres := hsum_Fdb.hasSum
  rwa [htsum_eq] at hres

private lemma F_db_sub_two_F_da (k : ℕ) :
    F_db (k : ℝ) - 2 * F_da 0 (k : ℝ) =
      OMA.S_mo_456433.c k *
        ((66 * (k : ℝ) ^ 2 + 37 * (k : ℝ) + 4) *
          (3 * (harmonic (3 * k) : ℝ) - 2 * (harmonic (2 * k) : ℝ) + 3 * (harmonic k : ℝ)) -
          (108 * (k : ℝ) ^ 2 + 92 * (k : ℝ) + 23) / (2 * (k : ℝ) + 1)) := by
  unfold F_db F_da dlogU_dx dlogU_da
  rw [U_zero_nat]
  have hlog27 : Real.log 27 = 3 * Real.log 3 := by
    rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have hlog729 : Real.log 729 = 6 * Real.log 3 := by
    rw [show (729 : ℝ) = (3 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have h4k : gammaLogDeriv (4 * (k : ℝ) + 1) = gammaLogDeriv 1 + (harmonic (4 * k) : ℝ) := by
    rw [show 4 * (k : ℝ) + 1 = ((4 * k : ℕ) : ℝ) + 1 by push_cast; ring, gammaLogDeriv_nat_add_one]
  have h3k : gammaLogDeriv (3 * (k : ℝ) + 1) = gammaLogDeriv 1 + (harmonic (3 * k) : ℝ) := by
    rw [show 3 * (k : ℝ) + 1 = ((3 * k : ℕ) : ℝ) + 1 by push_cast; ring, gammaLogDeriv_nat_add_one]
  have h2k : gammaLogDeriv (2 * (k : ℝ) + 1) = gammaLogDeriv 1 + (harmonic (2 * k) : ℝ) := by
    rw [show 2 * (k : ℝ) + 1 = ((2 * k : ℕ) : ℝ) + 1 by push_cast; ring, gammaLogDeriv_nat_add_one]
  have h2k1 : gammaLogDeriv (2 * (k : ℝ) + 2) = gammaLogDeriv 1 + (harmonic (2 * k) : ℝ) + 1 / (2 * (k : ℝ) + 1) := by
    rw [show 2 * (k : ℝ) + 2 = ((2 * k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
        gammaLogDeriv_nat_add_one, harmonic_succ]
    push_cast; rw [← one_div]; ring
  rw [show 1 + 3 * (0 : ℝ) = 1 by ring, show 1 + (0 : ℝ) = 1 by ring,
      show 4 * (k : ℝ) + 1 + 2 * 0 = 4 * (k : ℝ) + 1 by ring,
      show (k : ℝ) + 1 + 0 = (k : ℝ) + 1 by ring,
      show (k : ℝ) + 1 + 2 * 0 = (k : ℝ) + 1 by ring,
      show 2 * (k : ℝ) + 1 + 0 = 2 * (k : ℝ) + 1 by ring,
      h4k, h3k, h2k, h2k1, gammaLogDeriv_nat_add_one, hlog27, hlog729]
  have hd : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hd]
  ring

/-- Identity (3): `∑' k, c_k * ((66k^2 + 37k + 4)(3 H_{3k} - 2 H_{2k} + 3 H_k) - (108k^2 + 92k + 23)/(2k+1)) = 0`. -/
private lemma identity3 :
    HasSum (fun k : ℕ => OMA.S_mo_456433.c k *
        ((66 * (k : ℝ) ^ 2 + 37 * (k : ℝ) + 4) *
          (3 * (harmonic (3 * k) : ℝ) - 2 * (harmonic (2 * k) : ℝ) + 3 * (harmonic k : ℝ)) -
          (108 * (k : ℝ) ^ 2 + 92 * (k : ℝ) + 23) / (2 * (k : ℝ) + 1))) 0 := by
  have h := hasSum_F_db_zero.sub (hasSum_F_da_zero.mul_left 2)
  rw [mul_zero, sub_zero] at h
  refine h.congr_fun fun k => ?_
  exact (F_db_sub_two_F_da k).symm

end OMA.P_mo_456433

theorem OMA.solution : type_of% @OMA.S_mo_456433.main :=
  ⟨OMA.P_mo_456433.identity1, OMA.P_mo_456433.identity2, OMA.P_mo_456433.identity3⟩
