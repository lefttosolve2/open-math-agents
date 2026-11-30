-- Adapted from lefttosolve2/open-math-agents#84262 (Apache-2.0); modified.
import OMAStatements.S_mo_327308
import Mathlib

namespace OMA.P_mo_327308

open Filter Topology

noncomputable def xs (n : ℕ) : ℝ := -1 / ((n : ℝ) + 1)
noncomputable def es (n : ℕ) : ℝ := Real.exp (-((n : ℝ) + 1) ^ 2)
noncomputable def ys (n : ℕ) : ℝ := xs n - es n

theorem es_pos (n : ℕ) : 0 < es n := Real.exp_pos _

theorem one_le (n : ℕ) : (1 : ℝ) ≤ (n : ℝ) + 1 := by
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

theorem es_le (n : ℕ) : es n ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  unfold es
  have h1 : ((n : ℝ) + 1) ^ 2 + 1 ≤ Real.exp (((n : ℝ) + 1) ^ 2) := Real.add_one_le_exp _
  have hn := one_le n
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith

theorem es_le' (n : ℕ) : es n ≤ 1 / ((n : ℝ) + 1) := by
  refine (es_le n).trans ?_
  have hn := one_le n
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

theorem xs_neg (n : ℕ) : xs n < 0 := by
  unfold xs
  have hn := one_le n
  exact div_neg_of_neg_of_pos (by norm_num) (by linarith)

theorem ys_neg (n : ℕ) : ys n < 0 := by
  unfold ys; linarith [xs_neg n, es_pos n]

theorem xs_mono : StrictMono xs := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  unfold xs
  have hn := one_le n
  rw [neg_div, neg_div, neg_lt_neg_iff]
  apply one_div_lt_one_div_of_lt (by linarith)
  push_cast; linarith

theorem es_anti (n : ℕ) : es (n + 1) < es n := by
  unfold es
  apply Real.exp_lt_exp.mpr
  have hn := one_le n
  push_cast
  nlinarith

theorem ys_mono : StrictMono ys := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  unfold ys
  linarith [xs_mono (Nat.lt_succ_self n), es_anti n]

theorem sup_xs : (⨆ i, xs i) = 0 := by
  refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun n => (xs_neg n).le) fun w hw => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hw)
  refine ⟨n, ?_⟩
  unfold xs
  rw [neg_div]
  linarith

theorem sup_ys : (⨆ i, ys i) = 0 := by
  refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun n => (ys_neg n).le) fun w hw => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < -w / 2 by linarith)
  refine ⟨n, ?_⟩
  unfold ys xs
  rw [neg_div]
  linarith [es_le' n]

theorem ratio : Tendsto (fun n => |xs n - ⨆ i, xs i| / |ys n - ⨆ i, ys i|) atTop (𝓝 1) := by
  rw [sup_xs, sup_ys]
  have hv : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * es n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (mul_pos (by linarith [one_le n])
        (es_pos n)).le) fun n => ?_
    have hn := one_le n
    have := es_le n
    calc ((n : ℝ) + 1) * es n ≤ ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = 1 / ((n : ℝ) + 1) := by field_simp
  have h1 : Tendsto (fun n : ℕ => 1 / (1 + ((n : ℝ) + 1) * es n)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_const_nhds.add hv)
      (by norm_num : (1 : ℝ) + 0 ≠ 0)
    rw [add_zero, div_one] at this
    exact this
  refine h1.congr fun n => ?_
  have hn := one_le n
  have he := es_pos n
  rw [sub_zero, sub_zero, abs_of_neg (xs_neg n), abs_of_neg (ys_neg n)]
  have h1 : -xs n = 1 / ((n : ℝ) + 1) := by unfold xs; rw [neg_div, neg_neg]
  have h2 : -ys n = 1 / ((n : ℝ) + 1) + es n := by unfold ys; rw [neg_sub', h1]; ring
  rw [h1, h2]
  have h3 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  field_simp

theorem u_tendsto (m : ℕ) :
    Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ m * es N) atTop (𝓝 0) := by
  have hT : Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hw := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw
    (fun N => (mul_pos (pow_pos (by linarith [one_le N]) _) (es_pos N)).le) fun N => ?_
  have hn := one_le N
  simp only [Function.comp_apply, es]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply pow_le_pow_left₀ (by linarith)
  nlinarith

end OMA.P_mo_327308

open OMA.P_mo_327308 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_327308.main := by
  refine ⟨xs, ys, xs_mono, ys_mono, ?_, ?_, ⟨1, one_pos, ratio⟩, ?_⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨-xs 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Real.norm_eq_abs, abs_of_neg (xs_neg n)]
    linarith [xs_mono.monotone (Nat.zero_le n)]
  · refine isBounded_iff_forall_norm_le.mpr ⟨-ys 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Real.norm_eq_abs, abs_of_neg (ys_neg n)]
    linarith [ys_mono.monotone (Nat.zero_le n)]
  rintro ⟨f, hf, φ, hφ, hfx⟩
  rw [sup_xs] at hf
  have hga : AnalyticAt ℝ (fun z => f z - z) 0 := hf.sub analyticAt_id
  have hg : ∀ k, f (xs (φ k)) - xs (φ k) = -es (φ k) := by
    intro k; rw [hfx k]; unfold ys; ring
  have hx0 : Tendsto xs atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 (-0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.neg
    rw [neg_zero] at this
    refine this.congr fun n => ?_
    unfold xs; rw [neg_div]
  have ht : Tendsto (fun k => xs (φ k)) atTop (𝓝 0) := hx0.comp hφ.tendsto_atTop
  by_cases hz : ∀ᶠ z in 𝓝 (0 : ℝ), f z - z = 0
  · obtain ⟨k, hk⟩ := (ht.eventually hz).exists
    have := hg k
    linarith [es_pos (φ k)]
  · obtain ⟨m, g, hga', hg0, hgeq⟩ := hga.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
    have hc : 0 < ‖g 0‖ / 2 := by have := norm_pos_iff.mpr hg0; positivity
    have hev : ∀ᶠ z in 𝓝 (0 : ℝ), ‖g 0‖ / 2 < ‖g z‖ :=
      hga'.continuousAt.norm.eventually (eventually_gt_nhds (half_lt_self (norm_pos_iff.mpr hg0)))
    have hk1 := ht.eventually (hgeq.and hev)
    have hk2 := ((u_tendsto m).comp hφ.tendsto_atTop).eventually (gt_mem_nhds hc)
    obtain ⟨k, ⟨heq, hlt⟩, hu⟩ := (hk1.and hk2).exists
    simp only [Function.comp_apply] at hu
    set N := φ k
    have hn := one_le N
    have habs : |xs N| = 1 / ((N : ℝ) + 1) := by
      rw [abs_of_neg (xs_neg N)]; unfold xs; rw [neg_div, neg_neg]
    have hnorm : es N = |xs N| ^ m * ‖g (xs N)‖ := by
      have := congrArg (fun r : ℝ => ‖r‖) heq
      simp only [sub_zero, norm_smul, norm_pow, Real.norm_eq_abs] at this
      rw [hg k, abs_neg, abs_of_pos (es_pos N)] at this
      exact this
    have hprod : ((N : ℝ) + 1) ^ m * |xs N| ^ m = 1 := by
      rw [← mul_pow, habs, mul_one_div_cancel (by linarith), one_pow]
    have : ‖g 0‖ / 2 ≤ ((N : ℝ) + 1) ^ m * es N := by
      rw [hnorm, ← mul_assoc, hprod, one_mul]
      exact hlt.le
    linarith
