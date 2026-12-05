import OMAStatements.S_mo_510372
import Mathlib

open Filter OMA.S_mo_510372
open scoped Topology

private theorem centered_of_small (a : ℤ) (n : ℕ)
    (h : 2 * |a| < ((2 ^ n : ℕ) : ℤ)) :
    centered n (a : Cyclic n) = a := by
  unfold centered
  rw [ZMod.val_intCast]
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha] at h
    rw [Int.emod_eq_of_lt ha (by omega), if_pos h]
  · rw [abs_of_neg (lt_of_not_ge ha)] at h
    let m : ℤ := ((2 ^ n : ℕ) : ℤ)
    have he : a % m = a + m := by
      calc
        a % m = (a + m) % m := by simp
        _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
    change (if 2 * (a % m) < m then a % m else a % m - m) = a
    rw [he, if_neg (by omega)]
    omega

private theorem centered_eventually (a : ℤ) :
    ∀ᶠ n : ℕ in atTop, centered n (a : Cyclic n) = a := by
  filter_upwards [eventually_ge_atTop (2 * a.natAbs)] with n hn
  apply centered_of_small
  rw [← Int.natCast_natAbs]
  exact_mod_cast hn.trans_lt n.lt_two_pow_self

private noncomputable def approx (r : ℝ) (n : ℕ) : Cyclic n :=
  (⌊(2 : ℝ) ^ n * r⌋ : ℤ)

private theorem approx_tendsto (r : ℝ) :
    Tendsto (fun n => ZMod.toAddCircle (approx r n)) atTop
      (𝓝 (r : UnitAddCircle)) := by
  let f (n : ℕ) : ℝ := (⌊(2 : ℝ) ^ n * r⌋ : ℤ) / (2 : ℝ) ^ n
  have hf : Tendsto f atTop (𝓝 r) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    have hsmall := hpow.eventually (gt_mem_nhds hε)
    filter_upwards [hsmall] with n hn
    have hpos : 0 < (2 : ℝ) ^ n := by positivity
    have hle : f n ≤ r := by
      apply (div_le_iff₀ hpos).mpr
      rw [mul_comm]
      exact Int.floor_le _
    have hlt : r - f n < (1 / 2 : ℝ) ^ n := by
      rw [div_pow, one_pow]
      apply (lt_div_iff₀ hpos).mpr
      have he : f n * (2 : ℝ) ^ n = (⌊(2 : ℝ) ^ n * r⌋ : ℤ) := by
        exact div_mul_cancel₀ _ hpos.ne'
      rw [sub_mul, he, mul_comm r]
      linarith [Int.lt_floor_add_one ((2 : ℝ) ^ n * r)]
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    exact hlt.trans hn
  have hq := (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.tendsto.comp hf
  change Tendsto (fun n => (f n : UnitAddCircle)) atTop (𝓝 (r : UnitAddCircle)) at hq
  convert hq using 1
  funext n
  simp [approx, ZMod.toAddCircle_intCast, f]

theorem OMA.solution : type_of% @OMA.S_mo_510372.main := by
  constructor
  · intro a b
    filter_upwards [centered_eventually a, centered_eventually b, centered_eventually (a + b)]
      with n ha hb hab
    exact ⟨ha, hb, by simpa only [Int.cast_add] using hab⟩
  · intro x y
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨approx r, approx s, approx_tendsto r, approx_tendsto s, ?_, ?_⟩
    · simpa only [map_add] using (approx_tendsto r).add (approx_tendsto s)
    · intro a
      have h := (continuous_const_smul (T := UnitAddCircle) a).continuousAt.tendsto.comp
        (approx_tendsto r)
      simpa only [Function.comp_def, pairing, ← zsmul_eq_mul, map_zsmul] using h
